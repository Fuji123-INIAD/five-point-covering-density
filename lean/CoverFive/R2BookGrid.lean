import CoverFive.R2SeedGrid

namespace CoverFive.Finite.R2Composite

/-- Every positive record uses one period/center pair from a checked local
catalogue. Other tags are the original two short-slope cases. -/
def bookRecord (lookup : ℕ → Mask) (size : ℕ) (S : Shape) (z : ℕ) : Bool :=
  let tag := z%16384
  if tag<8192 then recordPass S tag
  else let i := tag-8192; decide (i<size) && covered (lookup i) S

theorem bookValid_of_holds {lookup : ℕ → Mask} {n : ℕ}
    (h : Holds (fun i => MaskKernel.valid (lookup i).period (lookup i).bits) 0 n) :
    ∀ i<n, (lookup i).Valid := by
  intro i hi
  exact (NativeSpec.valid_iff _).mp (h i (Nat.zero_le _) hi)

private theorem bookRecord_sound {lookup : ℕ → Mask} {n g z : ℕ} {S : Shape}
    (hv : ∀ i<n, (lookup i).Valid) (hs : Admitted g S) (h : bookRecord lookup n S z=true) :
    PeriodicBound S.points := by
  unfold bookRecord at h
  dsimp only at h
  split at h
  next => exact recordPass_sound hs h
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact covered_sound (hv _ h.1) h.2

def bookRecords (lookup : ℕ → Mask) (n : ℕ) : List Shape → ℕ → Bool
  | [],z => z==0
  | S::ss,z => bookRecord lookup n S z && bookRecords lookup n ss (z/16384)

private theorem bookRecords_sound {lookup : ℕ → Mask} {n g data : ℕ} {ss : List Shape}
    (hv : ∀ i<n, (lookup i).Valid) (h : bookRecords lookup n ss data=true) :
    ∀ S∈ss, Admitted g S → PeriodicBound S.points := by
  induction ss generalizing data with
  | nil => simp
  | cons a ss ih =>
    intro S hS hs
    simp only [bookRecords,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hS with rfl|ht
    · exact bookRecord_sound hv hs h.1
    · exact ih h.2 S ht hs

theorem physical_of_book {undo : ℕ → ℕ} {d g k l data n : ℕ} {seeds : List (ℕ × ℕ)} {lookup : ℕ → Mask}
    (he : seeds=anchorSeeds undo d g) (hv : ∀ i<n, (lookup i).Valid)
    (ok : bookRecords lookup n (seedFiber d k l seeds) data=true) : Physical undo d g k l := by
  intro j _ _ hs
  exact bookRecords_sound hv ok _ (mem_seedFiber he hs) hs

def checkedLeafRow (leaf : ℕ → ℕ → ℕ → Bool) (d g k : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], zs, ps => zs==0 && ps.isEmpty
  | l::ls, zs, ps =>
    let tag := zs%16384
    let tail := zs/16384
    if tag<4096 then pairTest d g k l tag && checkedLeafRow leaf d g k ls tail ps
    else if tag<8192 then
      (decide (k<d ∧ l<d) && signedShort d g k l (tag-4096)) && checkedLeafRow leaf d g k ls tail ps
    else match ps with
      | [] => false
      | p::rest => (tag==8192 && leaf k l p) &&
          checkedLeafRow leaf d g k ls tail rest

theorem checkedLeafRow_sound {forward undo : ℕ → ℕ} {d g k : ℕ} {leaf : ℕ → ℕ → ℕ → Bool}
    (he : ∀ k l p, leaf k l p=true → Physical undo d g k l)
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    {ls : List ℕ} {zs : ℕ} {ps : List ℕ} (h : checkedLeafRow leaf d g k ls zs ps=true) :
    ∀ l∈ls, MixedPair undo d g k l := by
  induction ls generalizing zs ps with
  | nil => simp
  | cons l ls ih =>
    intro t ht
    simp only [checkedLeafRow] at h
    split at h
    next =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨ok,tail⟩ := h
      rcases List.mem_cons.mp ht with rfl|ht
      · exact Or.inl ⟨_,ok⟩
      · exact ih tail _ ht
    next =>
      split at h
      next =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        rcases List.mem_cons.mp ht with rfl|ht
        · exact Or.inr (signedToPhysical forward undo moves h.1.1.1 h.1.1.2 h.1.2)
        · exact ih h.2 _ ht
      next =>
        cases ps with
        | nil => contradiction
        | cons p rest =>
          simp only [Bool.and_eq_true] at h
          rcases List.mem_cons.mp ht with rfl|ht
          · exact Or.inr (he _ _ _ h.1.2)
          · exact ih h.2 _ ht

def checkedLeafGrid (leaf : ℕ → ℕ → ℕ → Bool) (d g : ℕ) (ys : List ℕ) : List ℕ → List GridRow → Bool
  | [], [] => true
  | x::xs, r::rs => checkedLeafRow leaf d g x ys r.tags r.physical && checkedLeafGrid leaf d g ys xs rs
  | _, _ => false

theorem checkedLeafGrid_sound {forward undo : ℕ → ℕ} {d g : ℕ} {xs ys : List ℕ} {rs : List GridRow} {leaf : ℕ → ℕ → ℕ → Bool}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (he : ∀ k l p, leaf k l p=true → Physical undo d g k l)
    (good : checkedLeafGrid leaf d g ys xs rs=true) : Grid undo d g xs ys := by
  induction xs generalizing rs with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    cases rs with
    | nil => simp [checkedLeafGrid] at good
    | cons r rs =>
      simp only [checkedLeafGrid,Bool.and_eq_true] at good
      obtain ⟨row,tail⟩ := good
      intro k hk l hl
      rcases List.mem_cons.mp hk with rfl|hk
      · exact checkedLeafRow_sound he moves row l hl
      · exact ih tail _ hk _ hl

theorem bookGrid_of_check {forward undo : ℕ → ℕ} {d g n : ℕ} {xs ys : List ℕ} {rs : List GridRow}
    {seeds : List (ℕ × ℕ)} {lookup : ℕ → Mask}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (he : seeds=anchorSeeds undo d g) (hv : ∀ i<n, (lookup i).Valid)
    (good : checkedLeafGrid (fun k l p => bookRecords lookup n (seedFiber d k l seeds) p) d g ys xs rs=true) :
    Grid undo d g xs ys := checkedLeafGrid_sound moves (fun _ _ _ h => physical_of_book he hv h) good

end CoverFive.Finite.R2Composite
