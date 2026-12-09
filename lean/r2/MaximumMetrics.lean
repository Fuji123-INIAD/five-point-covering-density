import CoverFive.R2Main
import Lean.Util.ForEachExpr

/-! Measure declaration bodies without unfolding referenced constants. The data
and auxiliary checked proof terms in each module are included in its .olean size. -/
open Lean Elab Command in
run_cmd
  let env ← getEnv
  let measure (n : Name) (info : ConstantInfo) : CommandElabM Unit := do
    let .thmInfo thm := info | throwError "expected a theorem at {n}"
    let visited ← IO.mkRef (0 : Nat)
    thm.value.forEach fun _ => visited.modify (·+1)
    logInfo m!"PROOF {n} unique_nodes={← visited.get} tree_nodes={thm.value.sizeWithoutSharing}"
  let mut count := 0
  for d in List.range 2651 do
    let ns := `CoverFive.Finite.R2Composite
    for name in [((ns.str s!"SignedD{d}").str "complete"),
                 ((ns.str s!"GridD{d}").str "primitive_diameter"),
                 ((`CoverFive.Finite.RatioBatch).str s!"D{d}").str "full_diameter",
                 ((`CoverFive.R2Prime).str s!"MixedD{d}").str "full_diameter"] do
      if let some info := env.find? name then
        measure name info
        count := count+1
  unless count=2610 do throwError "expected 2610 diameter theorems, found {count}"
  for name in [`CoverFive.compositeResiduals, `CoverFive.universalPeriodicUpper,
               `CoverFive.fivePointMaximum, `CoverFive.bjrFivePointMaximum] do
    let some info := env.find? name | throwError "missing {name}"
    measure name info
