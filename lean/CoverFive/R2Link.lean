import CoverFive.R2Partition
import CoverFive.GeometrySharp

namespace CoverFive.R2Link

open R2Domain

/-- Link a partition proof to lists of theorem-bearing diameter bounds. This
interface uses only ordinary integer bitsets and the mathematical bounds. -/
theorem exhaust {signed grid thin mixed : List ℕ}
    (sLabels : R2Partition.encoded signed = R2Partition.signedMask)
    (gLabels : R2Partition.encoded grid = R2Partition.gridMask)
    (pLabels : (R2Partition.encoded thin ||| R2Partition.encoded mixed) = R2Partition.primeMask)
    (sBounds : ∀ d∈signed, Bound d) (gBounds : ∀ d∈grid, Bound d)
    (thinBounds : ∀ d∈thin, Bound d) (mixedBounds : ∀ d∈mixed, Bound d)
    {d : ℕ} (lo : 33≤d) (hi : d≤2650) (h64 : d≠64) (hr : (d/11+1)^3≤2*d^2) : Bound d := by
  rcases R2Partition.alternative lo hi with hs|hg|hp|he
  · rw [←sLabels, R2Partition.bit_iff] at hs
    exact sBounds d hs
  · rw [←gLabels, R2Partition.bit_iff] at hg
    exact gBounds d hg
  · rw [←pLabels,Nat.testBit_or,Bool.or_eq_true,R2Partition.bit_iff,R2Partition.bit_iff] at hp
    exact hp.elim (thinBounds d) (mixedBounds d)
  · have he' : d=2629 ∨ (2640≤d ∧ d≤2645) := by
      simp only [R2Partition.already,List.mem_cons,List.not_mem_nil,or_false] at he
      omega
    exact False.elim ((Nat.not_lt_of_ge hr) (Geometry.rounded_low_cases he'))

end CoverFive.R2Link
