import CoverFive.R2Signed

namespace CoverFive.Finite.R2Composite

/-- The first stream contains 14-bit cells; only physical cells consume a
second payload, consisting of the slope or mask for each admissible lift. -/
structure GridRow where
  tags : ℕ
  physical : List ℕ

def gridRow (undo : ℕ → ℕ) (d g k : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], zs, ps => zs==0 && ps.isEmpty
  | l::ls, zs, ps =>
    let tag := zs%16384
    let tail := zs/16384
    if tag<4096 then pairTest d g k l tag && gridRow undo d g k ls tail ps
    else if tag<8192 then
      (decide (k<d ∧ l<d) && signedShort d g k l (tag-4096)) && gridRow undo d g k ls tail ps
    else match ps with
      | [] => false
      | p::rest => (tag==8192 && physicalRecords (fiber undo d g k l 0 (d/g+1)) p) &&
          gridRow undo d g k ls tail rest

theorem gridRow_sound {forward undo : ℕ → ℕ} {d g k : ℕ}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    {ls : List ℕ} {zs : ℕ} {ps : List ℕ} (h : gridRow undo d g k ls zs ps=true) :
    ∀ l∈ls, MixedPair undo d g k l := by
  induction ls generalizing zs ps with
  | nil => simp
  | cons l ls ih =>
    intro t ht
    simp only [gridRow] at h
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
          · exact Or.inr (liftSpan_of_records h.1.2)
          · exact ih h.2 _ ht

def gridCheck (undo : ℕ → ℕ) (d g : ℕ) (ys : List ℕ) : List ℕ → List GridRow → Bool
  | [], [] => true
  | x::xs, r::rs => gridRow undo d g x ys r.tags r.physical && gridCheck undo d g ys xs rs
  | _, _ => false

def Grid (undo : ℕ → ℕ) (d g : ℕ) (xs ys : List ℕ) : Prop :=
  ∀ k∈xs, ∀ l∈ys, MixedPair undo d g k l

theorem grid_of_check {forward undo : ℕ → ℕ} {d g : ℕ} {xs ys : List ℕ} {rs : List GridRow}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (good : gridCheck undo d g ys xs rs=true) : Grid undo d g xs ys := by
  induction xs generalizing rs with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    cases rs with
    | nil => simp [gridCheck] at good
    | cons r rs =>
      simp only [gridCheck,Bool.and_eq_true] at good
      obtain ⟨row,tail⟩ := good
      intro k hk l hl
      rcases List.mem_cons.mp hk with rfl|hk
      · exact gridRow_sound moves row l hl
      · exact ih tail _ hk _ hl

theorem grid_join_cols {u : ℕ → ℕ} {d g : ℕ} {xs a b : List ℕ}
    (p : Grid u d g xs a) (q : Grid u d g xs b) : Grid u d g xs (a++b) := by
  intro k hk l hl
  rcases List.mem_append.mp hl with h|h
  · exact p k hk l h
  · exact q k hk l h

theorem grid_join_rows {u : ℕ → ℕ} {d g : ℕ} {ys a b : List ℕ}
    (p : Grid u d g a ys) (q : Grid u d g b ys) : Grid u d g (a++b) ys := by
  intro k hk l hl
  rcases List.mem_append.mp hk with h|h
  · exact p k h l hl
  · exact q k h l hl

end CoverFive.Finite.R2Composite
