import CoverFive.R2ThinPrimes
import CoverFive.Remaining

namespace CoverFive.R2ThinFrontier

/-- Intermediate frontier after integrating exactly the 282 T20 prime
diameters. This theorem is independently buildable from their generated modules. -/
def OutsideThin : Prop := ∀ S : Finite.Shape,
    0 < S.a → S.a < S.b → S.b < S.c → S.c < S.d →
    33 ≤ S.d → S.d ≤ 2650 → S.d ∉ R2Prime.thinDiameters → S.d ≠ 64 → S.d ≠ 389 →
    (S.d/11+1)^3 ≤ 2*S.d^2 → Nat.gcd (Nat.gcd (Nat.gcd S.a S.b) S.c) S.d = 1 →
    S.a ≤ S.d-S.c → Finite.sieve S = false → PeriodicBound S.points

theorem remaining_of_outside (h : OutsideThin) : RemainingResiduals := by
  intro S ha hab hbc hcd lo hi h64 h389 hround hg hgap hfail
  by_cases hm : S.d ∈ R2Prime.thinDiameters
  · exact R2Prime.thin_periodic hm ha hab hbc hcd
  · exact h S ha hab hbc hcd lo hi hm h64 h389 hround hg hgap hfail

theorem periodicUpper_of_outside (h : OutsideThin) : UniversalPeriodicUpper :=
  periodicUpper_of_remaining (remaining_of_outside h)

theorem maximum_of_outside (h : OutsideThin) : FivePointMaximum :=
  maximum_of_periodicUpper (periodicUpper_of_outside h)

#print axioms remaining_of_outside
#print axioms periodicUpper_of_outside
#print axioms maximum_of_outside

end CoverFive.R2ThinFrontier
