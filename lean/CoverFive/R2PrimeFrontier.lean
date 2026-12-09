import CoverFive.R2AllPrimes
import CoverFive.Remaining

namespace CoverFive.R2PrimeFrontier

/-- The canonical primitive shapes with prime diameter have a cover over the
entire unbounded diameter range. -/
theorem normalizedPrimes : NormalizedUpperOn Nat.Prime := by
  intro a b c d hp ha hab hbc hcd hg hgap
  let S : Finite.Shape := ⟨a,b,c,d⟩
  by_cases large : 2651≤d
  · exact large_periodic ha hab hbc hcd large hg
  change PeriodicBound S.points
  by_cases small : d≤24
  · exact Finite.small_all (S:=S) (show 4≤d by omega) small ha hab hbc hcd
  by_cases middle : d≤32
  · apply Finite.window_all (S:=S) (show 25≤d by omega) middle ha hab hbc hcd hgap
    simp only [Finite.Shape.primitive,decide_eq_true_eq]
    simpa only [S,Nat.gcd_assoc] using hg
  exact R2Prime.prime_periodic (S:=S) (show 33≤d by omega) (show d≤2650 by omega) hp ha hab hbc hcd

/-- Within the T20 reduced window, only composite diameters still require
evidence. Diameter 64 is already handled by the original full-domain proof. -/
def CompositeResiduals : Prop := ∀ S : Finite.Shape,
    0 < S.a → S.a < S.b → S.b < S.c → S.c < S.d →
    33 ≤ S.d → S.d ≤ 2650 → ¬S.d.Prime → S.d ≠ 64 → (S.d/11+1)^3 ≤ 2*S.d^2 →
    Nat.gcd (Nat.gcd (Nat.gcd S.a S.b) S.c) S.d = 1 → S.a ≤ S.d-S.c →
    Finite.sieve S = false → PeriodicBound S.points

theorem remaining_of_composites (h : CompositeResiduals) : RemainingResiduals := by
  intro S ha hab hbc hcd lo hi h64 _ hround hg hgap hfail
  by_cases hp : S.d.Prime
  · exact R2Prime.prime_periodic lo hi hp ha hab hbc hcd
  · exact h S ha hab hbc hcd lo hi hp h64 hround hg hgap hfail

theorem periodicUpper_of_composites (h : CompositeResiduals) : UniversalPeriodicUpper :=
  periodicUpper_of_remaining (remaining_of_composites h)

theorem maximum_of_composites (h : CompositeResiduals) : FivePointMaximum :=
  maximum_of_periodicUpper (periodicUpper_of_composites h)

#print axioms normalizedPrimes
#print axioms remaining_of_composites
#print axioms periodicUpper_of_composites
#print axioms maximum_of_composites

end CoverFive.R2PrimeFrontier
