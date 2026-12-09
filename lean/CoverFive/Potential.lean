import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! T19's exact 256-entry certificate for the diameter-eight shape.
Words are ordered oldest to newest, with the oldest bit most significant. -/

namespace CoverFive.Lower

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Word where
  lag8 : Bool
  lag7 : Bool
  lag6 : Bool
  lag5 : Bool
  lag4 : Bool
  lag3 : Bool
  lag2 : Bool
  lag1 : Bool
  deriving DecidableEq

private abbrev Coordinates := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

instance : Fintype Word := Fintype.ofEquiv Coordinates {
  toFun := fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩
  invFun := fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩
  left_inv := by rintro ⟨a,b,c,d,e,f,g,h⟩; rfl
  right_inv := by rintro ⟨a,b,c,d,e,f,g,h⟩; rfl
}

/-- Append the new center choice and forget the oldest bit. -/
def advance (w : Word) (b : Bool) : Word :=
  ⟨w.lag7, w.lag6, w.lag5, w.lag4, w.lag3, w.lag2, w.lag1, b⟩

/-- At least one translate centered at the permitted offsets covers the current position. -/
def Legal (w : Word) (b : Bool) : Prop :=
  b = true ∨ w.lag1 = true ∨ w.lag3 = true ∨ w.lag4 = true ∨ w.lag8 = true

instance (w : Word) (b : Bool) : Decidable (Legal w b) := by unfold Legal; infer_instance

theorem state_count : Fintype.card Word = 256 := by decide

/-- State/label pairs specify directed edges, including their one-bit cost. -/
def edges : Finset (Word × Bool) := Finset.univ.filter fun e => Legal e.1 e.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge_count : edges.card = 496 := by decide

def wordIndex (w : Word) : ℕ :=
  128*w.lag8.toNat + 64*w.lag7.toNat + 32*w.lag6.toNat + 16*w.lag5.toNat +
  8*w.lag4.toNat + 4*w.lag3.toNat + 2*w.lag2.toNat + w.lag1.toNat

/-- Entries of the fixed bellman.txt, in increasing binary index order. -/
def table : List ℤ := [
  -24, -16, -19, -8, -16, -11, -11, 0, -21, -10, -14, -3, -14, -3, -3, 0,
  -24, -13, -13, -2, -17, -6, -6, 0, -17, -6, -6, 0, -6, 0, -3, 0,
  -16, -16, -16, -5, -6, -5, -5, 0, -20, -9, -9, 0, -9, 0, -3, 0,
  -20, -9, -9, 0, -9, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0,
  -21, -10, -19, -8, -18, -8, -8, 0, -10, 0, -8, 0, -8, 0, -3, 0,
  -23, -12, -12, -1, -12, -1, -3, 0, -12, -1, -3, 0, -6, 0, -3, 0,
  -18, -12, -12, -1, -7, -1, -3, 0, -12, -1, -3, 0, -6, 0, -3, 0,
  -12, -1, -3, 0, -6, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0,
  -21, -13, -13, -2, -18, -11, -11, 0, -21, -10, -11, 0, -11, 0, -3, 0,
  -13, -2, -3, 0, -11, 0, -3, 0, -11, 0, -3, 0, -6, 0, -3, 0,
  -18, -15, -15, -4, -7, -4, -4, 0, -15, -4, -4, 0, -6, 0, -3, 0,
  -15, -4, -4, 0, -6, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0,
  -18, -10, -15, -4, -7, -4, -4, 0, -10, 0, -4, 0, -6, 0, -3, 0,
  -15, -4, -4, 0, -6, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0,
  -15, -4, -4, 0, -6, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0,
  -12, -1, -3, 0, -6, 0, -3, 0, -9, 0, -3, 0, -6, 0, -3, 0]

theorem table_length : table.length = 256 := by decide

def potential (w : Word) : ℤ := table.getD (wordIndex w) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkTable : ∀ a b c d e f g h z : Bool,
    let w : Word := ⟨a,b,c,d,e,f,g,h⟩
    wordIndex w < 256 ∧ (-24 ≤ potential w ∧ potential w ≤ 0) ∧
      (Legal w z → 3 + potential (advance w z) ≤ 11 * (z.toNat : ℤ) + potential w) := by
  decide

theorem wordIndex_lt (w : Word) : wordIndex w < 256 := by
  cases w with
  | mk a b c d e f g h => exact (checkTable a b c d e f g h false).1

theorem potential_bounds (w : Word) : -24 ≤ potential w ∧ potential w ≤ 0 := by
  cases w with
  | mk a b c d e f g h => exact (checkTable a b c d e f g h false).2.1

theorem legal_edge (w : Word) (z : Bool) (h : Legal w z) :
    3 + potential (advance w z) ≤ 11 * (z.toNat : ℤ) + potential w := by
  cases w with
  | mk a b c d e f g k => exact (checkTable a b c d e f g k z).2.2 h

end CoverFive.Lower
