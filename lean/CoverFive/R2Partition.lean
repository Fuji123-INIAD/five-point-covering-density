import CoverFive.R2Domain
import Mathlib.Data.Nat.Prime.Basic

namespace CoverFive.R2Partition

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

/-- Each bit is tied to the diameter label on a theorem at the final link. -/
def encoded : List ℕ → ℕ
  | [] => 0
  | d::ds => 2^d ||| encoded ds

theorem bit_iff (ds : List ℕ) (d : ℕ) : (encoded ds).testBit d=true ↔ d∈ds := by
  induction ds with
  | nil => simp [encoded]
  | cons x xs ih =>
    simp only [encoded,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      ih,List.mem_cons]
    constructor
    · rintro (h|h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl h.symm
      · exact Or.inr h

def signedMask : ℕ := 0x740fddfddfdfffd7ff7ffffdf5f77f7fdffff7fffffddf7f7ff7ddfff7df7ff7ddf5df7ffdf77d7dfffff5ffddf7dfdd7fff7f75fffdfdf77fffff7fffdfdff5df5fffd7ff7fd75ffdf7fdfff7fd7fdf7f75df7f7dfffff5fffd7fffdf7dffdff5d77dfff7fff7f7ff7fdffd77dffff7df7dfdff5ffdff5dfffffd77dffffdff7d7dd7ddfff77f77f7ddf7ff7f7ff7ff7dd75ff7ff7d77f7dd77ffdff7fffdfdf7dffffffff7d7ff75df5f75ffff7fdffdf5f7ddffcfdb7cff3f6fd3feff9f6df9f7dd37eff1f0fd1ee753bc5d8fe5f7f45e376f8b4ccf87e3e16cef270dc9e605abe5c8246e0d89e364c98d44e062050607a060ed2a21438c08020083640c00070a400000094800622d00000000000000000004000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def gridMask : ℕ := 0x100401004010040100401004000040100c05024110844120501800038140905431105814161310d050361158541235519152741c1b345299179578f1f05d9d12555c9c7175f55f749b51f7d0d53fdf5f74b77d9dd25ffdf77f77f7ff75dfdb77d7fd7fdfddfdf75df7f7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d76d7df75de00000000

def primeMask : ℕ := 0x800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a2000000000

def already : List ℕ := [64,2629,2640,2641,2642,2643,2644,2645]

/-- Equality of the entire diameter bitset in one kernel reduction. -/
private theorem all_bits :
    ((((signedMask ||| gridMask) ||| primeMask) ||| encoded already) ||| (2^33-1)) = 2^2651-1 := by decide

/-- Finite diameter exhaustion. The prime mask is linked to actual
unconditional prime-diameter cover theorems by the root module. -/
theorem alternative {d : ℕ} (lo : 33≤d) (hi : d≤2650) :
    signedMask.testBit d=true ∨ gridMask.testBit d=true ∨ primeMask.testBit d=true ∨ d∈already := by
  have hb := congrArg (fun n : ℕ => n.testBit d) all_bits
  have hl : ¬d<33 := by omega
  have hr : d<2651 := by omega
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_false hl,decide_eq_true hr,
    Bool.or_false,Bool.or_eq_true,bit_iff] at hb
  tauto

#print axioms alternative

end CoverFive.R2Partition
