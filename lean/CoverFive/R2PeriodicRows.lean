import CoverFive.FiniteRows
import CoverFive.FiniteBlock

namespace CoverFive.Finite.R2Periodic

/-- A complete period of physical coordinates for which a fixed mask covers. -/
def base (w : Mask) (b c d : ℕ) : ℕ :=
  encodeRow (fun a => covered w ⟨a,b,c,d⟩) w.period

/-- Repeat a block of q bits.  The soundness implication also holds beyond
the requested interval and does not assume that the number of copies suffices. -/
def copies (q bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bits ||| (copies q bits n <<< q)

theorem covered_add_period (w : Mask) (a b c d : ℕ) :
    covered w ⟨a+w.period,b,c,d⟩ = covered w ⟨a,b,c,d⟩ := by
  simp [covered,rot]

theorem copies_sound (w : Mask) (b c d n a : ℕ)
    (h : (copies w.period (base w b c d) n).testBit a = true) :
    covered w ⟨a,b,c,d⟩ = true := by
  induction n generalizing a with
  | zero => simp [copies] at h
  | succ n ih =>
    rw [copies,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ((bit_encodeRow _ _ _).mp h).2
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have eqn := covered_add_period w (a-w.period) b c d
      rw [Nat.sub_add_cancel h.1] at eqn
      exact eqn.trans (ih _ h.2)

/-- A tag of zero nominates all translates of a good residue. A tag of a+1
nominates just a. Both forms are checked against the same finite cover predicate. -/
abbrev Entry := ℕ × ℕ

def entryBits (lookup : ℕ → Mask) (limit b c d : ℕ) (e : Entry) : ℕ :=
  if e.1 < limit then
    let w := lookup e.1
    match e.2 with
    | 0 => copies w.period (base w b c d) (b/w.period+1)
    | a+1 => if covered w ⟨a,b,c,d⟩ then 2^a else 0
  else 0

theorem entry_sound {lookup : ℕ → Mask} {limit : ℕ}
    (book : ∀ i<limit, (lookup i).Valid) (b c d a : ℕ) (e : Entry)
    (h : (entryBits lookup limit b c d e).testBit a = true) :
    PeriodicBound (Shape.mk a b c d).points := by
  rcases e with ⟨i,tag⟩
  by_cases hi : i < limit
  · cases tag with
    | zero =>
      simp only [entryBits,hi,if_true] at h
      exact covered_sound (book _ hi) (copies_sound _ _ _ _ _ _ h)
    | succ x =>
      by_cases hx : covered (lookup i) ⟨x,b,c,d⟩ = true
      · simp only [entryBits,hi,if_true,hx,Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst a
        exact covered_sound (book _ hi) hx
      · simp [entryBits,hi,hx] at h
  · simp [entryBits,hi] at h

def unionBits (lookup : ℕ → Mask) (limit b c d : ℕ) : List Entry → ℕ
  | [] => 0
  | e :: es => entryBits lookup limit b c d e ||| unionBits lookup limit b c d es

theorem union_sound {lookup : ℕ → Mask} {limit : ℕ}
    (book : ∀ i<limit, (lookup i).Valid) (b c d a : ℕ) (es : List Entry)
    (h : (unionBits lookup limit b c d es).testBit a = true) :
    PeriodicBound (Shape.mk a b c d).points := by
  induction es with
  | nil => simp [unionBits] at h
  | cons e es ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (entry_sound book b c d a e) ih

/-- Set inclusion of physical coordinates; the required bits may be supplied
by a proved sieve, by an interval, or by the full row. -/
def check (lookup : ℕ → Mask) (limit b c d required : ℕ) (es : List Entry) : Bool :=
  (required &&& unionBits lookup limit b c d es) == required

theorem check_sound {lookup : ℕ → Mask} {limit b c d required : ℕ} {es : List Entry}
    (book : ∀ i<limit, (lookup i).Valid)
    (ok : check lookup limit b c d required es = true) {a : ℕ}
    (ha : required.testBit a = true) : PeriodicBound (Shape.mk a b c d).points := by
  apply union_sound book b c d a es
  have eqn : required &&& unionBits lookup limit b c d es = required := by
    simpa only [check,beq_iff_eq] using ok
  have bits := congrArg (fun n : ℕ => n.testBit a) eqn
  simpa only [Nat.testBit_and,ha,Bool.true_and] using bits

theorem candidates_bound {row : ℕ → ℕ → ℕ} {lookup : ℕ → Mask} {limit b c d : ℕ}
    {es : List Entry} (spec : ∀ h x y, (row h y).testBit x = true ↔
      x<y ∧ fourPass h x y = false)
    (book : ∀ i<limit, (lookup i).Valid)
    (ok : check lookup limit b c d (candidates row d b c) es = true)
    {a : ℕ} (hbc : b<c) (h : a<b ∧ a≤d-c ∧ fourPass d a c=false ∧
      fourPass d a b=false ∧ fourPass c a b=false) : PeriodicBound (Shape.mk a b c d).points :=
  check_sound book ok ((candidates_correct spec hbc).2 h)

def physical (b : ℕ) : ℕ := encodeRow (fun a => decide (0<a)) b

/-- Check every row of b for one fixed c, indexed by its physical b. -/
def checkFiber (lookup : ℕ → Mask) (limit d c : ℕ) (entries : ℕ → List Entry) : Bool :=
  (List.range c).all fun b => check lookup limit b c d (physical b) (entries b)

theorem fiber_sound {lookup : ℕ → Mask} {limit d c : ℕ} {entries : ℕ → List Entry}
    (book : ∀ i<limit, (lookup i).Valid) (ok : checkFiber lookup limit d c entries = true) :
    RowBound d c 0 c := by
  intro a b ha hab _ hbc
  have h := List.all_eq_true.mp ok b (List.mem_range.mpr hbc)
  apply check_sound book h
  exact (bit_encodeRow _ _ _).2 ⟨hab,by simpa using ha⟩

end CoverFive.Finite.R2Periodic
