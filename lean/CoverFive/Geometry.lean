import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! Integer pigeonholing for the short noncollinear lift. We count normalized
four-tuples exactly. An extra cyclic parameter counts translates in each
quotient fiber, avoiding the need to choose representatives of a lattice
quotient. No real volume or approximation is used. -/

namespace CoverFive.Geometry

abbrev Box (d : ℕ) := Fin 4 → Fin (d + 1)
abbrev Anchored (d : ℕ) := {p : Box d // ¬ ∀ i, 0 < (p i).val}

private def positiveEquiv (d : ℕ) :
    {p : Box d // ∀ i, 0 < (p i).val} ≃ (Fin 4 → Fin d) where
  toFun p := fun i => ⟨(p.1 i).val - 1, by have h := (p.1 i).isLt; have := p.2 i; omega⟩
  invFun p := ⟨fun i => (p i).succ, fun i => Nat.succ_pos _⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (p.1 i).val - 1 + 1 = (p.1 i).val
    have := p.2 i
    omega
  right_inv p := by funext i; apply Fin.ext; simp

/-- Number of normalized four-tuples. Normalization identifies them with the
integer triples for which the span of the three coordinates and zero is ≤ d. -/
theorem card_anchored (d : ℕ) : Fintype.card (Anchored d) = (d+1)^4 - d^4 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_congr (positiveEquiv d)]
  simp [Box]

private theorem zero_coordinate {d : ℕ} (p : Anchored d) : ∃ i, (p.val i).val = 0 := by
  by_contra! h
  exact p.property (fun i => Nat.pos_of_ne_zero (h i))

private def coord {d : ℕ} (p : Anchored d) (i : Fin 4) : ℤ := (p.val i).val

/-- Subtract coordinate zero to return to the three-dimensional lattice. -/
def differences {d : ℕ} (p : Anchored d) (i : Fin 3) : ℤ := coord p i.succ - coord p 0

theorem differences_injective {d : ℕ} : Function.Injective (differences (d := d)) := by
  intro p q he
  have hs : ∀ i : Fin 4, coord p i - coord q i = coord p 0 - coord q 0 := by
    intro k
    exact Fin.cases (by rfl) (fun i => by
      have h := congrFun he i
      unfold differences at h
      omega) k
  obtain ⟨i, hi⟩ := zero_coordinate p
  obtain ⟨j, hj⟩ := zero_coordinate q
  have h₁ := hs i
  have h₂ := hs j
  unfold coord at h₁ h₂
  rw [hi] at h₁
  rw [hj] at h₂
  apply Subtype.ext
  funext k
  apply Fin.ext
  have h₃ := hs k
  unfold coord at h₃
  omega

theorem threshold_count {d : ℕ} (hd : 2662 ≤ d) :
    (22*d)^3 < ((d+1)^4 - d^4)*d := by
  have hpoly : (d+1)^4 = d^4 + (4*d^3+6*d^2+4*d+1) := by ring
  rw [hpoly, Nat.add_sub_cancel_left]
  calc
    (22*d)^3 = (4*2662)*d^3 := by ring
    _ ≤ (4*d)*d^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)
    _ = (4*d^3)*d := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- Signed residual at each of the four coordinates, including 0 at index 0.
The fifth point (d,t) also has zero residual. -/
def residual (v : Fin 3 → ℤ) (d : ℕ) (t : ℤ) (y : Fin 3 → ℤ) : Fin 4 → ℤ :=
  Fin.cons 0 (fun i => t * v i - (d:ℤ) * y i)

/-- Bézout identity for the inhomogeneous direction (a,b,c,d). -/
def Primitive (v : Fin 3 → ℤ) (d : ℕ) : Prop :=
  ∃ z : Fin 3 → ℤ, ∃ w : ℤ, z 0*v 0 + z 1*v 1 + z 2*v 2 + w*(d:ℤ) = 1

theorem primitive_of_gcd {a b c d : ℕ} (h : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) :
    Primitive ![(a:ℤ), (b:ℤ), (c:ℤ)] d := by
  let ab := Nat.gcd a b
  let abc := Nat.gcd ab c
  have h0 : (1:ℤ) = (Nat.gcd abc d : ℕ) := by exact_mod_cast h.symm
  have h1 := Nat.gcd_eq_gcd_ab a b
  have h2 := Nat.gcd_eq_gcd_ab ab c
  have h3 := Nat.gcd_eq_gcd_ab abc d
  change (ab:ℤ) = _ at h1
  change (abc:ℤ) = _ at h2
  refine ⟨![Nat.gcdA a b * Nat.gcdA ab c * Nat.gcdA abc d,
    Nat.gcdB a b * Nat.gcdA ab c * Nat.gcdA abc d, Nat.gcdB ab c * Nat.gcdA abc d],
    Nat.gcdB abc d, ?_⟩
  simp
  rw [h0, h3, h2, h1]
  ring

private def remFin {N : ℕ} (hp : 0 < N) (z : ℤ) : Fin N :=
  ⟨(z % (N:ℤ)).toNat, by
    have h := Int.emod_lt_of_pos z (show (0:ℤ) < N by exact_mod_cast hp)
    omega⟩

private theorem remFin_dvd {N : ℕ} {hp : 0 < N} {z w : ℤ} (h : remFin hp z = remFin hp w) :
    (N:ℤ) ∣ w-z := by
  apply Int.modEq_iff_dvd.mp
  change z % (N:ℤ) = w % (N:ℤ)
  have he := congrArg Fin.val h
  change (z % (N:ℤ)).toNat = (w % (N:ℤ)).toNat at he
  have hn : (N:ℤ) ≠ 0 := by omega
  have hz := Int.emod_nonneg z hn
  have hw := Int.emod_nonneg w hn
  omega

/-- A narrow noncollinear lift for every primitive direction of diameter
at least 2662. The assertion compares every pair of residuals; hence it is
the full width estimate and includes the 0 residual of both endpoints. -/
theorem short_lift {d : ℕ} (hd : 2662 ≤ d) (v : Fin 3 → ℤ) (hprim : Primitive v d) :
    ∃ t : ℤ, ∃ y : Fin 3 → ℤ,
      (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, 11*(residual v d t y i - residual v d t y j) ≤ (d:ℤ) := by
  classical
  let M := 22*d
  have hM : 0 < M := by dsimp [M]; omega
  let f (X : Anchored d × Fin d) (i : Fin 3) : Fin M :=
    remFin hM (differences X.1 i + 22 * (X.2.val:ℤ) * v i)
  have hcard : Fintype.card (Fin 3 → Fin M) < Fintype.card (Anchored d × Fin d) := by
    rw [Fintype.card_prod, card_anchored]
    simpa [M] using threshold_count hd
  obtain ⟨⟨p,k⟩, ⟨q,l⟩, hneq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let t := (l.val:ℤ) - k.val
  have hex (i : Fin 3) : ∃ z : ℤ, differences p i - differences q i =
      22 * (t*v i - (d:ℤ)*z) := by
    have he := remFin_dvd (congrFun heq i)
    change (M:ℤ) ∣ (differences q i + 22*(l.val:ℤ)*v i) -
        (differences p i + 22*(k.val:ℤ)*v i) at he
    obtain ⟨z,hz⟩ := he
    refine ⟨z, ?_⟩
    dsimp [M, t] at hz ⊢
    push_cast at hz
    linear_combination -hz
  choose y hy using hex
  refine ⟨t, y, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hnone
    have hh (i : Fin 3) : t*v i - (d:ℤ)*y i = 0 :=
      Classical.byContradiction (fun hn => hnone ⟨i,hn⟩)
    have hdiff : differences p = differences q := by
      funext i
      have h := hy i
      rw [hh i] at h
      omega
    have hpq := differences_injective hdiff
    have hty (i : Fin 3) : t*v i = (d:ℤ)*y i := by have := hh i; omega
    obtain ⟨z, w, hzw⟩ := hprim
    let K := z 0*y 0 + z 1*y 1 + z 2*y 2 + w*t
    have hK : t = (d:ℤ)*K := by
      dsimp [K]
      linear_combination -t*hzw + z 0*hty 0 + z 1*hty 1 + z 2*hty 2
    have hdpos : (0:ℤ) < d := by omega
    have htlo : -(d:ℤ) < t := by dsimp [t]; have := k.isLt; omega
    have hthi : t < (d:ℤ) := by dsimp [t]; have := l.isLt; omega
    have hz : K = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hneg | hpos
      · have h₁ : K ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left h₁ hdpos.le
        nlinarith
      · have h₁ : 1 ≤ K := by omega
        have := mul_le_mul_of_nonneg_left h₁ hdpos.le
        nlinarith
    rw [hz, mul_zero] at hK
    apply hneq
    have hkl : k = l := by apply Fin.ext; dsimp [t] at hK; omega
    exact Prod.ext hpq hkl
  · have hres (i : Fin 4) :
        22*residual v d t y i = (coord p i - coord q i) - (coord p 0 - coord q 0) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [residual]
      · have h := hy j
        simp only [residual, Fin.cons_succ]
        unfold differences at h
        omega
    intro i j
    have hi := hres i
    have hj := hres j
    have hpi := (p.val i).isLt
    have hpj := (p.val j).isLt
    have hqi := (q.val i).isLt
    have hqj := (q.val j).isLt
    unfold coord at hi hj
    omega

end CoverFive.Geometry
