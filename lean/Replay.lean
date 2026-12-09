import CoverFive.MaskKernel

/-! Streaming recheck of the decimal witnesses printed by the fixed C++
generator. No Mathlib native objects or kernel computation shortcuts are
required to build this executable. -/

open CoverFive.MaskKernel

private def expectedTotal : Nat := 6051776
private def diameterLimit : Nat := 2661

private structure Counts where
  rows : Nat := 0
  lastKey : Nat := 0
  maxPeriod : Nat := 0
  currentD : Nat := 0
  currentRows : Nat := 0
  perDiameter : Array Nat := Array.replicate (diameterLimit+1) 0

private def failAt {α : Type} (rows : Nat) (reason : String) : IO α :=
  throw (IO.userError s!"row {rows+1}: {reason}")

private def acceptRow (s : Counts) (d a b c q mask : Nat) : IO Counts := do
  unless 0<a && a<b && b<c && c<d && d≤diameterLimit do
    failAt s.rows "labels out of order or diameter out of range"
  unless a≤d-c do failAt s.rows "weak reflection condition failed"
  unless Nat.gcd (Nat.gcd (Nat.gcd a b) c) d == 1 do
    failAt s.rows "labels are not primitive"
  let base := diameterLimit+1
  let key := ((d*base+a)*base+b)*base+c
  unless s.lastKey < key do failAt s.rows "duplicate or out-of-order label"
  unless 0<q && q≤55 do failAt s.rows "period outside 1..55"
  unless valid q mask do failAt s.rows "mask width or density failed"
  unless covered q mask a b c d do failAt s.rows "mask misses a residue"
  let same := s.currentD == d
  return {
    rows := s.rows + 1
    lastKey := key
    maxPeriod := max s.maxPeriod q
    currentD := d
    currentRows := if same then s.currentRows + 1 else 1
    perDiameter := if same then s.perDiameter else s.perDiameter.set! s.currentD s.currentRows
  }

private def replay (expected : Nat) (fullRun : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  let mut counts : Counts := {}
  let mut fields : Array Nat := #[]
  let mut value := 0
  let mut digits := 0
  repeat
    let buffer ← stdin.read 65536
    if buffer.isEmpty then break
    for byte in buffer do
      let code := byte.toNat
      if 48 ≤ code && code ≤ 57 then
        if digits == 17 then failAt counts.rows "field exceeds 17 decimal digits"
        if digits > 0 && value == 0 then failAt counts.rows "leading zero"
        value := value*10+(code-48)
        digits := digits+1
      else if code == 32 then
        if digits == 0 || fields.size ≥ 5 then failAt counts.rows "invalid field separator"
        fields := fields.push value
        value := 0
        digits := 0
      else if code == 10 then
        if digits == 0 || fields.size != 5 then failAt counts.rows "expected exactly six fields"
        if counts.rows ≥ expected then failAt counts.rows "extra row"
        counts ← acceptRow counts fields[0]! fields[1]! fields[2]! fields[3]! fields[4]! value
        fields := #[]
        value := 0
        digits := 0
      else
        failAt counts.rows "expected ASCII decimal digits, single spaces and LF"
  if digits != 0 || !fields.isEmpty then failAt counts.rows "unterminated final row"
  if counts.rows != expected then
    throw (IO.userError s!"wrong record count: read {counts.rows}, expected {expected}")
  let totals := counts.perDiameter.set! counts.currentD counts.currentRows
  IO.println "diameter\trecords"
  for d in [4:diameterLimit+1] do
    let n := totals[d]!
    if fullRun || n != 0 then IO.println s!"{d}\t{n}"
  (← IO.getStdout).flush
  let mode := if fullRun then "full" else "fixture"
  IO.eprintln s!"mode={mode} accepted={counts.rows} max_period={counts.maxPeriod}"
  (← IO.getStderr).flush

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] => replay expectedTotal true
    | ["--fixture", n] =>
      match n.toNat? with
      | some k => replay k false
      | none => throw (IO.userError "non-numeric fixture size")
    | _ => throw (IO.userError "usage: t20_replay [--fixture expected_rows]")
    return 0
  catch e =>
    IO.eprintln e.toString
    return 1
