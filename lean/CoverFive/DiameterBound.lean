import CoverFive.Large
import CoverFive.GeometryFive
import CoverFive.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CoverFive

/-- A rational certificate for the general diameter estimate. It records
an actual periodic cover plus an integer width with w³ ≤ 2d². -/
theorem cubic_certificate {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) :
    ∃ w : ℕ, w^3 ≤ 2*d^2 ∧ ∃ q : ℕ, 0<q ∧ ∃ C : Finset ℕ, C ⊆ Finset.range q ∧
      (4*d)*C.card ≤ (d+w)*q ∧ Covers (fiveSet a b c d) (periodSet q C) := by
  let v : Fin 3→ℤ := ![(a:ℤ),(b:ℤ),(c:ℤ)]
  obtain ⟨t,y,hn,hw⟩ := Geometry.short_lift_cube (by omega : 0<d) v (Geometry.primitive_of_gcd hg)
  have he : FiveLiftExtraction := by
    intro P hinj hr
    obtain ⟨A,hs,_,hc⟩ := Geometry.five_colors P hinj hr
    exact ⟨A,hs,hc⟩
  obtain ⟨w,⟨i,j,hgap⟩,hc⟩ := cover_of_lift he ha hab hbc hcd hn
  exact ⟨w,by rw [hgap]; exact hw i j,hc⟩

/-- The BJR covering density as a function of primitive diameter. -/
theorem diameter_bound {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) :
    coveringDensity (fiveSet a b c d) ≤ (1+((2:ℝ)/d)^((1:ℝ)/3))/4 := by
  obtain ⟨w,hw,q,hq,C,hC,hsize,hcov⟩ := cubic_certificate ha hab hbc hcd hg
  have hp := periodic_frequency hq hC (fun n => -(n:ℤ)) (fun n => 2*n+1) (fun n => by dsimp; omega)
  have hm : (C.card : ℝ)/q ∈ densityValues (fiveSet a b c d) := ⟨by positivity,_,hcov,hp⟩
  apply le_trans (csInf_le (show BddBelow (densityValues (fiveSet a b c d)) from ⟨0,fun _ h => h.1⟩) hm)
  have hd : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have cub : (w:ℝ)^3 ≤ 2*(d:ℝ)^2 := by exact_mod_cast hw
  have cost : (4*(d:ℝ))*C.card ≤ ((d:ℝ)+w)*q := by exact_mod_cast hsize
  let R := ((2:ℝ)/d)^((1:ℝ)/3)
  have hR : R^3 = 2/(d:ℝ) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hR' : (d:ℝ)*R^3 = 2 := by rw [hR]; field_simp
  have cube : (w:ℝ)^3 ≤ ((d:ℝ)*R)^3 := by
    calc
      (w:ℝ)^3 ≤ 2*(d:ℝ)^2 := cub
      _ = ((d:ℝ)*R^3)*(d:ℝ)^2 := by rw [hR']
      _ = ((d:ℝ)*R)^3 := by ring
  have hwidth : (w:ℝ) ≤ (d:ℝ)*R := by
    apply le_of_not_gt
    intro hh
    have hdn : 0 ≤ (d:ℝ)*R := mul_nonneg hd.le (Real.rpow_nonneg (by positivity) _)
    exact (not_lt_of_ge cube) (pow_lt_pow_left₀ hh hdn (by decide : (3:ℕ) ≠ 0))
  change (C.card:ℝ)/q ≤ (1+R)/4
  apply (div_le_iff₀ hqR).mpr
  apply (mul_le_mul_left (show (0:ℝ)<4*d by positivity)).mp
  nlinarith only [cost,mul_le_mul_of_nonneg_right hwidth hqR.le]

end CoverFive
