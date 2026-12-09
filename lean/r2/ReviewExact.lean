import Main

/-! Uses the exact replay function from leanprover/lean4checker at the pinned
revision. This is a reviewer executable, outside every proof import graph. -/

open Lean in
private unsafe def reviewExact : IO Unit := do
  let some file ← IO.getEnv "T20_REVIEW_MODULES" | throw <| IO.userError "missing module list"
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let module := line.toName
      replayFromImports module
      IO.println s!"R2_REPLAYED {module}"

#eval reviewExact
