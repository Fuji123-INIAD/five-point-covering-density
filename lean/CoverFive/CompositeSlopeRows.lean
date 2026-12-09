import CoverFive.FiniteCompositeOrbit
import CoverFive.FastSlopeRows

namespace CoverFive.Finite

private theorem fourPass_swap (d x y : ℕ) : fourPass d x y = fourPass d y x := by
  apply Bool.eq_iff_iff.mpr
  simp only [fourPass_iff]
  constructor <;> rintro ⟨t,ht,hn,hw⟩ <;> refine ⟨t,ht,Ne.symm hn,?_⟩ <;> rwa [max_comm]

/-- Generate divisor columns using the low-residue and nonzero-difference
slope masks. Both arrays can be shared by all divisors at a fixed height. -/
def slopeDivisorColumn (d : ℕ) : ℕ → ℕ :=
  let lo := FastSlopeRows.cache d (FastSlopeRows.low d)
  let nz := FastSlopeRows.cache d (FastSlopeRows.different d)
  fun g => encodeRow (fun x => decide
    (FastSlopeRows.witnesses lo nz (min x g) (max x g) = 0)) d

theorem slopeDivisorColumn_eq (d g : ℕ) : slopeDivisorColumn d g = divisorColumn d g := by
  simp only [slopeDivisorColumn,divisorColumn,FastSlopeRows.cache_eq]
  apply congrArg (fun f => encodeRow f d)
  funext x
  have horder : min x g ≤ max x g := (min_le_left x g).trans (le_max_left x g)
  have h := FastSlopeRows.witnesses_nonzero horder d
  have hs : fourPass d (min x g) (max x g) = fourPass d x g := by
    by_cases hg : x≤g
    · rw [min_eq_left hg,max_eq_right hg]
    · rw [min_eq_right (by omega),max_eq_left (by omega),fourPass_swap d g x]
  rw [hs] at h
  cases hb : fourPass d x g with
  | false =>
    have hz : FastSlopeRows.witnesses (FastSlopeRows.low d) (FastSlopeRows.different d)
        (min x g) (max x g) = 0 := by
      by_contra hn
      have e := h.mp hn
      rw [hb] at e
      contradiction
    simp [hz]
  | true => simp [h.mpr hb]

/-- At fixed d store one full column for each proper positive divisor. Every
other array slot is zero. The original slope-mask arrays are shared by the
column builder at this height. -/
def cachedDivisorColumns (d : ℕ) : ℕ → ℕ :=
  let build := slopeDivisorColumn d
  FastSlopeRows.cache d (fun g => if 0<g ∧ g<d ∧ g ∣ d then build g else 0)

private theorem cachedDivisorColumn_gcd {d y : ℕ} (hy : 0<y) (hyd : y<d) :
    cachedDivisorColumns d (Nat.gcd y d) = divisorColumn d (Nat.gcd y d) := by
  have hg : 0<Nat.gcd y d ∧ Nat.gcd y d<d ∧ Nat.gcd y d ∣ d :=
    ⟨Nat.gcd_pos_of_pos_left d hy,(Nat.gcd_le_left d hy).trans_lt hyd,Nat.gcd_dvd_right y d⟩
  simp only [cachedDivisorColumns,FastSlopeRows.cache_eq,if_pos hg,slopeDivisorColumn_eq]

/-- An entire fixed-height family shares its divisor columns. A failed
modular inverse or wrong gcd target falls back to the original row. -/
def checkedOrbitRows (move : ℕ → ℕ → RowTransport) (d : ℕ) : ℕ → ℕ :=
  let columns := cachedDivisorColumns d
  fun y => if 0<y ∧ y<d ∧ (move d y).Valid d y then
    transportRow d y (move d y) (columns (Nat.gcd y d))
  else failedRow d y

theorem checkedOrbitRows_eq (move : ℕ → ℕ → RowTransport) : checkedOrbitRows move = failedRow := by
  funext d y
  unfold checkedOrbitRows
  split
  next hy =>
    rw [cachedDivisorColumn_gcd hy.1 hy.2.1]
    exact transportRow_correct hy.2.1 _ hy.2.2
  next => rfl

theorem residuals_checkedOrbitRows (d : ℕ) (move : ℕ → ℕ → RowTransport) :
    residualsAt d (checkedOrbitRows move) = residualsAt d failedRow := by
  rw [checkedOrbitRows_eq]

end CoverFive.Finite
