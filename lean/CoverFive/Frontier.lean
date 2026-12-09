import CoverFive.Large
import CoverFive.GeometryFive
import CoverFive.Density
import CoverFive.FiniteSieve

namespace CoverFive

theorem large_periodic {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c)
    (hcd : c<d) (hd : 2651≤d) (hg : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) :
    PeriodicBound (fiveSet a b c d) := by
  apply large_of_extraction _ ha hab hbc hcd hd hg
  intro P hP hnc
  obtain ⟨A,hs,_,hc⟩ := Geometry.five_colors P hP hnc
  exact ⟨A,hs,hc⟩

/-- The sole finite obligation is quantified over the mathematical inputs.
An incomplete file of successful witness records cannot inhabit this type. -/
def FiniteResidualUpper : Prop := ∀ S : Finite.Shape,
    0 < S.a → S.a < S.b → S.b < S.c → S.c < S.d → S.d ≤ 2650 →
    Nat.gcd (Nat.gcd (Nat.gcd S.a S.b) S.c) S.d = 1 → S.a ≤ S.d-S.c →
    Finite.sieve S = false → PeriodicBound S.points

theorem periodicUpper_of_residuals (h : FiniteResidualUpper) : UniversalPeriodicUpper := by
  apply periodicBound_all_of_normalized
  intro a b c d ha hab hbc hcd hg href
  by_cases hd : 2651≤d
  · exact large_periodic ha hab hbc hcd hd hg
  let S : Finite.Shape := ⟨a,b,c,d⟩
  change PeriodicBound S.points
  cases hh : Finite.sieve S with
  | true => exact Finite.sieve_sound ha hab hbc hcd hh
  | false => exact h S ha hab hbc hcd (by change d≤2650; omega) hg href hh

theorem maximum_of_residuals (h : FiniteResidualUpper) : FivePointMaximum :=
  maximum_of_periodicUpper (periodicUpper_of_residuals h)

end CoverFive
