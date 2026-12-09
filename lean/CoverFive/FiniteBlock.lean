import CoverFive.Finite

namespace CoverFive.Finite

/-- Each 64-bit data record contains the period in the low six bits and the
center mask above it. All arithmetic is unbounded Nat arithmetic. -/
def packedMask (data index : ℕ) : Mask :=
  let z := (data >>> (64*index)) % 2^64
  ⟨z%64,z/64⟩

/-- Check a short consecutive block of externally proposed dictionary keys.
The untrusted payload may have omitted leading zero digits; the list of
physical shapes fixes the extent. Bits beyond the block must vanish. -/
def checkBlock (lookup : ℕ → Mask) (limit width : ℕ) : List Shape → ℕ → Bool
  | [], data => data == 0
  | S::ss, data =>
      let i := data % (2^width)
      (decide (i<limit) && covered (lookup i) S) &&
        checkBlock lookup limit width ss (data >>> width)

theorem block_sound {lookup : ℕ → Mask} {limit width : ℕ}
    (book : ∀ i<limit, (lookup i).Valid) {shapes : List Shape} {data : ℕ}
    (ok : checkBlock lookup limit width shapes data = true) :
    ∀ S ∈ shapes, PeriodicBound S.points := by
  induction shapes generalizing data with
  | nil => simp
  | cons a as ih =>
    simp only [checkBlock,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro S h
    rcases List.mem_cons.mp h with rfl|hs
    · exact covered_sound (book _ ok.1.1) ok.1.2
    · exact ih ok.2 S hs

/-- Within a single ordinate c, split by bounded intervals of b. -/
def part (d c lo hi : ℕ) : List Shape :=
  (List.range (hi-lo)).flatMap fun i =>
    (List.range (lo+i)).filterMap fun a => if 0<a then some ⟨a,lo+i,c,d⟩ else none

def RowBound (d c lo hi : ℕ) : Prop :=
  ∀ a b, 0<a → a<b → lo≤b → b<hi → PeriodicBound (Shape.mk a b c d).points

theorem rowBound_of_block {lookup : ℕ → Mask} {limit width d c lo hi data : ℕ}
    (book : ∀ i<limit, (lookup i).Valid)
    (ok : checkBlock lookup limit width (part d c lo hi) data = true) : RowBound d c lo hi := by
  intro a b ha hab hlo hhi
  apply block_sound book ok
  apply List.mem_flatMap.mpr
  refine ⟨b-lo,List.mem_range.mpr (by omega),List.mem_filterMap.mpr ⟨a,?_,?_⟩⟩
  · exact List.mem_range.mpr (by omega)
  · simp [ha,Nat.add_sub_of_le hlo]

theorem joinRows {d c lo mid hi} (l : RowBound d c lo mid) (r : RowBound d c mid hi) :
    RowBound d c lo hi := by
  intro a b ha hab hlo hhi
  by_cases hm : b<mid
  · exact l a b ha hab hlo hm
  · exact r a b ha hab (by omega) hhi

def TopBound (d lo hi : ℕ) : Prop :=
  ∀ a b c, 0<a → a<b → b<c → lo≤c → c<hi → PeriodicBound (Shape.mk a b c d).points

theorem singleTop {d c} (h : RowBound d c 0 c) : TopBound d c (c+1) := by
  intro a b k ha hab hbk hlo hhi
  have hk : k=c := by omega
  subst k
  exact h a b ha hab (by omega) hbk

theorem joinTops {d lo mid hi} (l : TopBound d lo mid) (r : TopBound d mid hi) :
    TopBound d lo hi := by
  intro a b c ha hab hbc hlo hhi
  by_cases hm : c<mid
  · exact l a b c ha hab hbc hlo hm
  · exact r a b c ha hab hbc (by omega) hhi

theorem ofTopBound {d} (h : TopBound d 0 d) {S : Shape} (he : S.d=d)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points := by
  cases S with
  | mk a b c k =>
    change k=d at he
    subst k
    exact h a b c ha hab hbc (Nat.zero_le _) hcd

structure CertifiedPart where
  inputs : List Shape
  sound : ∀ S∈inputs, PeriodicBound S.points

theorem union_sound (parts : List CertifiedPart) {S : Shape}
    (h : S ∈ parts.flatMap CertifiedPart.inputs) : PeriodicBound S.points := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp h
  exact p.sound S hp

/-- Positive and corruption controls for the reflected mask and index formats.
67 encodes centers {0,1,6} modulo eleven. -/
theorem format_controls :
    (Mask.mk 11 67).Valid ∧ covered ⟨11,67⟩ ⟨1,3,4,8⟩ = true ∧
    ¬ (Mask.mk 0 0).Valid ∧ ¬ (Mask.mk 11 2115).Valid ∧ ¬ (Mask.mk 11 15).Valid ∧
    covered ⟨11,66⟩ ⟨1,3,4,8⟩ = false ∧
    checkBlock (fun _ => ⟨11,67⟩) 1 2 [⟨1,3,4,8⟩] 0 = true ∧
    checkBlock (fun _ => ⟨11,67⟩) 1 2 [⟨1,3,4,8⟩] 1 = false ∧
    checkBlock (fun _ => ⟨11,67⟩) 1 2 [⟨1,3,4,8⟩] 4 = false := by decide

end CoverFive.Finite
