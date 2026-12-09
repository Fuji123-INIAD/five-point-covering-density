import CoverFive.FiniteOrbit
import CoverFive.FiniteEnumerator
import Mathlib.Data.ZMod.Units

namespace CoverFive.Finite

/-- Multiply by `forward` to move y into its gcd class representative; `undo`
recovers original coordinates. Both numbers are allowed to be proposed. -/
structure RowTransport where
  forward : ℕ
  undo : ℕ

def RowTransport.Valid (r : RowTransport) (d y : ℕ) : Prop :=
  r.undo * r.forward ≡ 1 [MOD d] ∧ (r.forward*y)%d = Nat.gcd y d

instance (r : RowTransport) (d y : ℕ) : Decidable (r.Valid d y) := by
  unfold RowTransport.Valid
  infer_instance

/-- Existence on all positive residue labels, for arbitrary composite or
prime d. The representative is the original gcd, without division by a
nonunit modulo d. -/
theorem gcd_transport_exists {d y : ℕ} (hy : 0<y) (hyd : y<d) :
    ∃ r : RowTransport, r.forward<d ∧ r.undo<d ∧ r.Valid d y := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨g,hgd,u,hu,hyu⟩ := ZMod.eq_unit_mul_divisor (y : ZMod d)
  obtain ⟨v,rfl⟩ := hu
  let f := ((↑v⁻¹ : ZMod d)).val
  let k := ((v : ZMod d)).val
  have e₁ : y ≡ k*g [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simpa only [k,Nat.cast_mul,ZMod.natCast_zmod_val] using hyu)
  have e₂ : f*y ≡ g [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simp [f,Nat.cast_mul,ZMod.natCast_zmod_val,hyu,← mul_assoc])
  have inv : k*f ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simp [k,f,Nat.cast_mul,ZMod.natCast_zmod_val])
  have gd : g = Nat.gcd y d := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ hgd
      exact (e₁.dvd_iff hgd).mpr (dvd_mul_left _ _)
    · apply (e₂.dvd_iff (Nat.gcd_dvd_right y d)).mp
      exact (Nat.gcd_dvd_left y d).trans (dvd_mul_left _ _)
  refine ⟨⟨f,k⟩,ZMod.val_lt _,ZMod.val_lt _,inv,?_⟩
  have hg : Nat.gcd y d < d := (Nat.gcd_le_left d hy).trans_lt hyd
  simpa only [Nat.ModEq,gd,Nat.mod_eq_of_lt hg] using e₂

private theorem restoreLabel {d u v x : ℕ} (inverse : u*v ≡ 1 [MOD d]) (hx : x<d) :
    (u*((v*x)%d))%d = x := by
  calc
    _ = (u*(v*x))%d := (Nat.mod_modEq (v*x) d).mul_left u
    _ = ((u*v)*x)%d := by rw [Nat.mul_assoc]
    _ = (1*x)%d := inverse.mul_right x
    _ = x := by rw [one_mul,Nat.mod_eq_of_lt hx]

/-- Unit actions preserve both the existence and the nonexistence of a
passing slope. This second direction is needed when replaying failed rows. -/
theorem fourPass_unit_eq {d x y u v : ℕ} (hx : x<d) (hy : y<d)
    (inverse : v*u ≡ 1 [MOD d]) :
    fourPass d ((u*x)%d) ((u*y)%d) = fourPass d x y := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fourPass_of_scaled (by omega) u
  · intro h
    apply fourPass_of_scaled (by omega) v
    rwa [restoreLabel inverse hx,restoreLabel inverse hy]

/-- Full-width failure column for the representative `g`. A transported
query is allowed to land on either side of `g`, including zero. -/
def divisorColumn (d g : ℕ) : ℕ := encodeRow (fun z => !(fourPass d z g)) d

/-- Pull the full-width representative column back to the ordered original
y-row. Each output bit needs one modular multiply and one bit test. -/
def transportRow (d y : ℕ) (r : RowTransport) (column : ℕ) : ℕ :=
  encodeRow (fun x => column.testBit ((r.forward*x)%d)) y

private theorem encodeRow_values {p q : ℕ → Bool} (n : ℕ)
    (eqn : ∀ x<n, p x = q x) : encodeRow p n = encodeRow q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [encodeRow,eqn n (by omega),ih (fun x hx => eqn x (by omega))]

theorem transportRow_correct {d y : ℕ} (hy : y<d) (r : RowTransport) (hr : r.Valid d y) :
    transportRow d y r (divisorColumn d (Nat.gcd y d)) = failedRow d y := by
  apply encodeRow_values
  intro x hx
  have small : (r.forward*x)%d < d := Nat.mod_lt _ (by omega)
  have hpass := fourPass_unit_eq (hx.trans hy) hy hr.1
  rw [hr.2] at hpass
  apply Bool.eq_iff_iff.mpr
  simp [divisorColumn,bit_encodeRow,small,hpass]

/-- Assemble all original rows from a proposed inverse-pair table and one
full-width failure column per divisor. Out-of-domain rows keep their defining
mathematical values. -/
def divisorRows (move : ℕ → ℕ → RowTransport) (col : ℕ → ℕ → ℕ) (d y : ℕ) : ℕ :=
  if 0<y ∧ y<d then transportRow d y (move d y) (col d (Nat.gcd y d))
  else failedRow d y

theorem divisorRows_eq {move : ℕ → ℕ → RowTransport} {col : ℕ → ℕ → ℕ}
    (hm : ∀ d y, 0<y → y<d → (move d y).Valid d y)
    (hc : ∀ d g, 0<g → g<d → g ∣ d → col d g = divisorColumn d g) :
    divisorRows move col = failedRow := by
  funext d y
  unfold divisorRows
  split
  next hy =>
    rw [hc d _ (Nat.gcd_pos_of_pos_left d hy.1) ((Nat.gcd_le_left d hy.1).trans_lt hy.2)
      (Nat.gcd_dvd_right y d)]
    exact transportRow_correct hy.2 _ (hm d y hy.1 hy.2)
  next => rfl

/-- Certificate consumers can keep the original shape enumeration, including
its gcd, reflection and all five four-point tests. -/
theorem residuals_divisorRows {move : ℕ → ℕ → RowTransport} {col : ℕ → ℕ → ℕ}
    (hm : ∀ d y, 0<y → y<d → (move d y).Valid d y)
    (hc : ∀ d g, 0<g → g<d → g ∣ d → col d g = divisorColumn d g) (d : ℕ) :
    residualsAt d (divisorRows move col) = residualsAt d failedRow := by
  rw [divisorRows_eq hm hc]

/-- Explicitly exercise the nonunit gcd class at d=30, y=12. Multiplication
by 13 sends 12 to 6; the inverse multiplier is 7. -/
theorem composite_transport_example :
    transportRow 30 12 ⟨13,7⟩ (divisorColumn 30 6) = failedRow 30 12 :=
  transportRow_correct (by decide) ⟨13,7⟩ (by decide)

end CoverFive.Finite
