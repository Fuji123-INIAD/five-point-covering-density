import CoverFive.FiniteEnumerator
import Mathlib.Data.Nat.ModEq

/-! T19's three-intersection test intersects sets of *slopes*. Once the
`low` and `different` rows have been formed, each pair uses two big-integer
AND operations and one zero test. The full row retains its formal x=0 bit. -/
namespace CoverFive.Finite.FastSlopeRows

def low (h x : ℕ) : ℕ :=
  encodeRow (fun t => decide (11*((t*x)%h) ≤ h)) h

def different (h delta : ℕ) : ℕ :=
  encodeRow (fun t => decide ((t*delta)%h ≠ 0)) h

def witnesses (lo nz : ℕ → ℕ) (x y : ℕ) : ℕ := (lo x &&& lo y) &&& nz (y-x)

private theorem some_bit {z : ℕ} : z ≠ 0 ↔ ∃ t, z.testBit t = true := by
  constructor
  · intro hn
    by_contra hnone
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    cases he : z.testBit i with
    | false => simp
    | true => exact False.elim (hnone ⟨i,he⟩)
  · rintro ⟨t,hb⟩ rfl
    simpa using hb

private theorem unequal_iff {x y : ℕ} (hxy : x≤y) (h t : ℕ) :
    (t*(y-x))%h ≠ 0 ↔ (t*x)%h ≠ (t*y)%h := by
  apply not_congr
  change (t*(y-x))%h = 0 ↔ t*x ≡ t*y [MOD h]
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left t hxy), ← Nat.mul_sub, Nat.dvd_iff_mod_eq_zero]

theorem witnesses_nonzero {x y : ℕ} (hxy : x≤y) (h : ℕ) :
    witnesses (low h) (different h) x y ≠ 0 ↔ fourPass h x y = true := by
  rw [some_bit, fourPass_iff]
  have hm (r s : ℕ) : 11*max r s ≤ h ↔ 11*r ≤ h ∧ 11*s ≤ h := by
    rcases le_total r s with h₁ | h₁
    · rw [max_eq_right h₁]; omega
    · rw [max_eq_left h₁]; omega
  simp only [witnesses,Nat.testBit_and,Bool.and_eq_true,low,different,bit_encodeRow,
    decide_eq_true_eq,unequal_iff hxy,hm]
  constructor
  · rintro ⟨t,⟨⟨ht,hx⟩,_,hy⟩,_,hne⟩
    exact ⟨t,ht,hne,hx,hy⟩
  · rintro ⟨t,ht,hne,hx,hy⟩
    exact ⟨t,⟨⟨ht,hx⟩,ht,hy⟩,ht,hne⟩

/-- Cache the useful finite prefix. Outside it the original function gives
mathematically identical answers, so the row replacement has no side conditions. -/
def cache (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  let a := Array.ofFn (fun i : Fin n => f i.val)
  fun x => if h : x < a.size then a[x] else f x

theorem cache_eq (n : ℕ) (f : ℕ → ℕ) : cache n f = f := by
  funext x
  unfold cache
  split <;> simp

private theorem encode_congr {p q : ℕ → Bool} (n : ℕ) (h : ∀ x<n, p x=q x) :
    encodeRow p n = encodeRow q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encodeRow, h n (by omega), ih (fun x hx => h x (by omega))]

/-- Returns a function of the row ordinate y. The two finite arrays can be
constructed once at each height and shared across all ordinates and pairs. -/
def indexedRow (h : ℕ) : ℕ → ℕ :=
  let lo := cache h (low h)
  let nz := cache h (different h)
  fun y => encodeRow (fun x => decide (witnesses lo nz x y = 0)) y

theorem indexedRow_eq (h y : ℕ) : indexedRow h y = failedRow h y := by
  simp only [indexedRow,failedRow,cache_eq]
  apply encode_congr
  intro x hx
  have e := witnesses_nonzero hx.le h
  cases hb : fourPass h x y with
  | false =>
    have hz : witnesses (low h) (different h) x y = 0 := by
      by_contra hn
      have hbit := e.mp hn
      rw [hb] at hbit
      contradiction
    simp [hz]
  | true => simp [e.mpr hb]

/-- Exact ordered output of the residual enumerator, including multiplicities. -/
theorem residuals_eq (d : ℕ) : residualsAt d indexedRow = residualsAt d failedRow := by
  have e : indexedRow = failedRow := by funext h y; exact indexedRow_eq h y
  rw [e]

/-- At composite height 33 the only successful slope for (2,4) is 17;
(1,4) has none. These checks exercise the distinct-residue mask. -/
theorem slope_controls : witnesses (low 33) (different 33) 2 4 = 2^17 ∧
    witnesses (low 33) (different 33) 1 4 = 0 := by decide

end CoverFive.Finite.FastSlopeRows
