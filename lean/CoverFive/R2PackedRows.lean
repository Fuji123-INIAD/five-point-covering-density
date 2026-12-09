import CoverFive.R2PeriodicAnalytic

namespace CoverFive.Finite.R2Periodic

/-- Each entry has a key in its low bits and an optional physical-coordinate
tag in its upper bits. The existing certificate checker authenticates the
decoded list, including any extra, truncated or incorrectly packed entry. -/
def unpackEntries (keyWidth tagWidth : ℕ) : ℕ → ℕ → List Entry
  | 0, _ => []
  | n+1, data => (data % 2^keyWidth, (data >>> keyWidth) % 2^tagWidth) ::
      unpackEntries keyWidth tagWidth n (data >>> (keyWidth+tagWidth))

def packedEntryAt (keyWidth tagWidth : ℕ) (rows : Array (ℕ × ℕ)) (b : ℕ) : List Entry :=
  let entry := rows[b]?.getD (0,0)
  unpackEntries keyWidth tagWidth entry.1 entry.2

def positiveBits (b : ℕ) := (2^(b-1)-1) <<< 1

theorem positiveBits_mem {a b : ℕ} (ha : 0<a) (hab : a<b) : (positiveBits b).testBit a=true := by
  rw [positiveBits,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

def checkSpan (lookup : ℕ → Mask) (limit d c lo hi : ℕ) (es : ℕ → List Entry)
    (xs : ℕ → List ℕ) : Bool :=
  (List.range (hi-lo)).all fun j =>
    hybridCheck lookup limit (lo+j) c d (positiveBits (lo+j)) (es j) (xs j)

theorem span_sound {lookup : ℕ → Mask} {limit d c lo hi : ℕ} {es : ℕ → List Entry}
    {xs : ℕ → List ℕ} (book : ∀ i<limit, (lookup i).Valid)
    (ok : checkSpan lookup limit d c lo hi es xs = true) : RowBound d c lo hi := by
  intro a b ha hab hlo hhi
  have h := List.all_eq_true.mp ok (b-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo] at h
  exact hybrid_sound book h (positiveBits_mem ha hab)

end CoverFive.Finite.R2Periodic
