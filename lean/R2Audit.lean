import CoverFive.R2Main
import CoverFive.ArbitraryDensity

set_option autoImplicit false

#check CoverFive.universalPeriodicUpper
#check CoverFive.fivePointMaximum
#check CoverFive.bjrFivePointMaximum
#print CoverFive.UniversalPeriodicUpper
#print CoverFive.FivePointMaximum
#print CoverFive.PeriodicBound

example : ∀ S : Finset ℤ, S.card = 5 →
    ∃ q : ℕ, 0 < q ∧ ∃ C : Finset ℕ, C ⊆ Finset.range q ∧
      11*C.card ≤ 3*q ∧ CoverFive.Covers S (CoverFive.periodSet q C) :=
  CoverFive.universalPeriodicUpper

example : IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ CoverFive.coveringDensity S = δ} (3/11) :=
  CoverFive.fivePointMaximum

example : IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ CoverFive.BJR.finiteDensity S = δ} (3/11) :=
  CoverFive.bjrFivePointMaximum

#print axioms CoverFive.R2Prime.prime_periodic
#print axioms CoverFive.R2SignedBand.signed_periodic
#print axioms CoverFive.R2GridBand.grid_periodic
#print axioms CoverFive.R2Partition.alternative
#print axioms CoverFive.compositeResiduals
#print axioms CoverFive.s0_density_eq
#print axioms CoverFive.BJR.coveringDensity_eq_finiteDensity
#print axioms CoverFive.BJR.coveringDensity_eq_inf_liminf
#print axioms CoverFive.universalPeriodicUpper
#print axioms CoverFive.fivePointMaximum
#print axioms CoverFive.bjrFivePointMaximum
