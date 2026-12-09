import Init

/-! Executable arithmetic shared by the stand-alone record reader and the
Mathlib proof in NativeSpec. Masks are natural numbers, so shifts do not lose
high bits. The final intersection restricts attention to the period. -/

namespace CoverFive.MaskKernel

def rot (q m s : Nat) : Nat :=
  (m <<< (s % q)) ||| (m >>> (q - s % q))

def covered (q m a b c d : Nat) : Bool :=
  let full := 2^q - 1
  let hit := (((m ||| rot q m a) ||| rot q m b) ||| rot q m c) ||| rot q m d
  (hit &&& full) == full

def centerCount (bits : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => centerCount bits i + (if bits.testBit i then 1 else 0)

def valid (q bits : Nat) : Bool :=
  decide (0 < q ∧ bits < 2^q ∧ 11 * centerCount bits q ≤ 3*q)

end CoverFive.MaskKernel
