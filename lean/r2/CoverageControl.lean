import CoverFive.R2SeedGrid

namespace CoverFive.R2CoverageControl
open Finite Finite.R2Composite

private def fiber := seedFiber 33 4 9 (anchorSeeds id 33 1)

/-- At diameter 33, these two distinct original configurations go to the
same normalized pair of residues. One codeword is needed for each. -/
theorem exact_fiber : fiber = [⟨1,4,9,33⟩,⟨2,8,18,33⟩] := by decide

/-- Both individual rows have valid periodic covers. The first mask uses
five of nineteen residues. The second uses six of twenty-three. -/
theorem both_positive :
    fastRecord ⟨1,4,9,33⟩ 0x3e4e000 = true ∧
    fastRecord ⟨2,8,18,33⟩ 0x124925e000 = true := by decide

/-- The complete word is accepted. Either one-row truncation is rejected
even though its retained periodic mask is valid on its own original set. -/
theorem detects_missing_input :
    seedRecords fiber 0x24924bc000000000000000003e4e000 = true ∧
    seedRecords fiber 0x3e4e000 = false ∧
    seedRecords fiber 0x124925e000 = false := by decide

#print axioms exact_fiber
#print axioms both_positive
#print axioms detects_missing_input
end CoverFive.R2CoverageControl
