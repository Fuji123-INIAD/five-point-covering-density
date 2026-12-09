import CoverFive.R2BJR
import CoverFive.R2Link
import CoverFive.R2SignedBand
import CoverFive.R2GridBand
import CoverFive.R2PrimeFrontier

namespace CoverFive

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- The labels here come from the very same entries that carry the proofs. -/
private theorem signed_labels : R2Partition.encoded R2SignedBand.diameters = R2Partition.signedMask := by decide
private theorem grid_labels : R2Partition.encoded R2GridBand.diameters = R2Partition.gridMask := by decide

private theorem prime_labels :
    (R2Partition.encoded R2Prime.thinDiameters ||| R2Partition.encoded R2Prime.mixedDiameters) =
      R2Partition.primeMask := by decide

theorem compositeResiduals : R2PrimeFrontier.CompositeResiduals := by
  intro S ha hab hbc hcd lo hi _ h64 hr hg hgap _
  have bound := R2Link.exhaust signed_labels grid_labels prime_labels
    (fun _ h => R2SignedBand.signed_periodic h)
    (fun _ h => R2GridBand.grid_periodic h)
    (fun _ h _ he h₁ h₂ h₃ h₄ _ _ => R2Prime.thin_periodic (he.symm ▸ h) h₁ h₂ h₃ h₄)
    (fun _ h _ he h₁ h₂ h₃ h₄ _ _ => R2Prime.mixed_periodic (he.symm ▸ h) h₁ h₂ h₃ h₄)
    lo hi h64 hr
  exact bound S rfl ha hab hbc hcd hg hgap

theorem universalPeriodicUpper : UniversalPeriodicUpper :=
  R2PrimeFrontier.periodicUpper_of_composites compositeResiduals

theorem fivePointMaximum : FivePointMaximum :=
  maximum_of_periodicUpper universalPeriodicUpper

theorem bjrFivePointMaximum :
    IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ BJR.finiteDensity S = δ} (3/11) :=
  BJR.maximum_iff_finite.mp fivePointMaximum

#check bjrFivePointMaximum
#print axioms bjrFivePointMaximum
#check universalPeriodicUpper
#check fivePointMaximum
#print axioms compositeResiduals
#print axioms universalPeriodicUpper
#print axioms fivePointMaximum

end CoverFive
