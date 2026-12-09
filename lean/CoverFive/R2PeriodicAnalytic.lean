import CoverFive.R2PeriodicRows
import CoverFive.FiniteSieve

namespace CoverFive.Finite.R2Periodic

/-- If the periodic catalogue misses a coordinate, check the five analytic
deletions at that physical coordinate. Each surviving bit carries a proof. -/
def analyticBits (b c d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    (if 0<x ∧ x<b ∧ b<c ∧ c<d ∧ sieve ⟨x,b,c,d⟩ = true then 2^x else 0)
      ||| analyticBits b c d xs

theorem analyticBits_sound (b c d a : ℕ) (xs : List ℕ)
    (h : (analyticBits b c d xs).testBit a = true) :
    PeriodicBound (Shape.mk a b c d).points := by
  induction xs with
  | nil => simp [analyticBits] at h
  | cons x xs ih =>
    rw [analyticBits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · by_cases hx : 0<x ∧ x<b ∧ b<c ∧ c<d ∧ sieve ⟨x,b,c,d⟩ = true
      · rw [if_pos hx,Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst a
        exact sieve_sound hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
      · simp [hx] at h
    · exact ih h

def hybridCheck (lookup : ℕ → Mask) (limit b c d required : ℕ)
    (es : List Entry) (xs : List ℕ) : Bool :=
  (required &&& (unionBits lookup limit b c d es ||| analyticBits b c d xs)) == required

theorem hybrid_sound {lookup : ℕ → Mask} {limit b c d required : ℕ} {es : List Entry} {xs : List ℕ}
    (book : ∀ i<limit, (lookup i).Valid)
    (ok : hybridCheck lookup limit b c d required es xs = true) {a : ℕ}
    (ha : required.testBit a = true) : PeriodicBound (Shape.mk a b c d).points := by
  have eqn : required &&& (unionBits lookup limit b c d es ||| analyticBits b c d xs) = required := by
    simpa only [hybridCheck,beq_iff_eq] using ok
  have bits := congrArg (fun n : ℕ => n.testBit a) eqn
  simp only [Nat.testBit_and,ha,Bool.true_and,Nat.testBit_or,Bool.or_eq_true] at bits
  exact bits.elim (union_sound book b c d a es) (analyticBits_sound b c d a xs)

def hybridFiber (lookup : ℕ → Mask) (limit d c : ℕ) (es : ℕ → List Entry) (xs : ℕ → List ℕ) : Bool :=
  (List.range c).all fun b => hybridCheck lookup limit b c d (physical b) (es b) (xs b)

theorem hybridFiber_sound {lookup : ℕ → Mask} {limit d c : ℕ}
    {es : ℕ → List Entry} {xs : ℕ → List ℕ}
    (book : ∀ i<limit, (lookup i).Valid) (ok : hybridFiber lookup limit d c es xs = true) :
    RowBound d c 0 c := by
  intro a b ha hab _ hbc
  have h := List.all_eq_true.mp ok b (List.mem_range.mpr hbc)
  apply hybrid_sound book h
  exact (bit_encodeRow _ _ _).2 ⟨hab,by simpa using ha⟩

end CoverFive.Finite.R2Periodic
