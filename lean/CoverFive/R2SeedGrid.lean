import CoverFive.R2MixedGrid
import CoverFive.NativeSpec

namespace CoverFive.Finite.R2Composite

/-- For a strictly internal smallest coordinate, weak reflection implies
`2*a<d`. Only these physical anchors can occur in any fiber at this gcd. -/
def anchorSeeds (undo : ℕ → ℕ) (d g : ℕ) : List (ℕ × ℕ) :=
  (List.range d).filterMap fun a => if 0<a ∧ 2*a<d ∧ Nat.gcd a d=g then some (a,undo a) else none

/-- Recover only the two coordinates that vary with the normalized pair. Any
additional nonprimitive tuples in this superset must also pass the checker. -/
def seedFiber (d k l : ℕ) (seeds : List (ℕ × ℕ)) : List Shape :=
  seeds.filterMap fun p =>
    let b := (p.2*k)%d
    let c := (p.2*l)%d
    if p.1<b ∧ b<c ∧ p.1≤d-c then some ⟨p.1,b,c,d⟩ else none

theorem mem_seedFiber {undo : ℕ → ℕ} {d g k l j : ℕ} {seeds : List (ℕ × ℕ)}
    (he : seeds=anchorSeeds undo d g) (had : Admitted g (liftShape undo d g k l j)) :
    liftShape undo d g k l j∈seedFiber d k l seeds := by
  let a := g*j
  let b := (undo a*k)%d
  let c := (undo a*l)%d
  change 0<a ∧ a<b ∧ b<c ∧ c<d ∧ a≤d-c ∧ Nat.gcd a d=g ∧ _ at had
  rcases had with ⟨ha,hab,hbc,hcd,hgap,hg,_⟩
  have hseed : (a,undo a)∈seeds := by
    rw [he]
    exact List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),by simp [ha,show 2*a<d by omega,hg]⟩
  apply List.mem_filterMap.mpr
  refine ⟨(a,undo a),hseed,?_⟩
  change (if a<b ∧ b<c ∧ a≤d-c then some (Shape.mk a b c d) else none)=some _
  rw [if_pos ⟨hab,hbc,hgap⟩]
  rfl

/-- Kernel-reduced population count. This is the arithmetic equality proved
by NativeSpec.valid_iff and does not use native evaluation. -/
def fastRecord (S : Shape) (z : ℕ) : Bool :=
  let tag := physTag z
  if tag<4096 then shortPass S.c S.a S.b tag
  else if tag<8192 then shortPass (S.d-S.a) (S.b-S.a) (S.c-S.a) (tag-4096)
  else (tag==8192) && MaskKernel.valid (physMask z).period (physMask z).bits && covered (physMask z) S

private theorem fastRecord_eq (S : Shape) (z : ℕ) : fastRecord S z=recordPass S z := by
  have he : MaskKernel.valid (physMask z).period (physMask z).bits=decide (physMask z).Valid := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,NativeSpec.valid_iff]
  simp only [recordPass,fastRecord,he]

def seedRecords : List Shape → ℕ → Bool
  | [],z => z==0
  | S::ss,z => fastRecord S z && seedRecords ss (nextRecord z)

private theorem seedRecord_sound {g data : ℕ} {ss : List Shape} (h : seedRecords ss data=true) :
    ∀ S∈ss, Admitted g S → PeriodicBound S.points := by
  induction ss generalizing data with
  | nil => simp
  | cons a ss ih =>
    intro S hS hs
    simp only [seedRecords,Bool.and_eq_true,fastRecord_eq] at h
    rcases List.mem_cons.mp hS with rfl|ht
    · exact recordPass_sound hs h.1
    · exact ih h.2 S ht hs

theorem physical_of_seeds {undo : ℕ → ℕ} {d g k l data : ℕ} {seeds : List (ℕ × ℕ)}
    (he : seeds=anchorSeeds undo d g) (ok : seedRecords (seedFiber d k l seeds) data=true) :
    Physical undo d g k l := by
  intro j _ _ hs
  exact seedRecord_sound ok _ (mem_seedFiber he hs) hs

def seedRow (seeds : List (ℕ × ℕ)) (d g k : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], zs, ps => zs==0 && ps.isEmpty
  | l::ls, zs, ps =>
    let tag := zs%16384
    let tail := zs/16384
    if tag<4096 then pairTest d g k l tag && seedRow seeds d g k ls tail ps
    else if tag<8192 then
      (decide (k<d ∧ l<d) && signedShort d g k l (tag-4096)) && seedRow seeds d g k ls tail ps
    else match ps with
      | [] => false
      | p::rest => (tag==8192 && seedRecords (seedFiber d k l seeds) p) &&
          seedRow seeds d g k ls tail rest

theorem seedRow_sound {forward undo : ℕ → ℕ} {d g k : ℕ} {seeds : List (ℕ × ℕ)}
    (he : seeds=anchorSeeds undo d g)
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    {ls : List ℕ} {zs : ℕ} {ps : List ℕ} (h : seedRow seeds d g k ls zs ps=true) :
    ∀ l∈ls, MixedPair undo d g k l := by
  induction ls generalizing zs ps with
  | nil => simp
  | cons l ls ih =>
    intro t ht
    simp only [seedRow] at h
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
          · exact Or.inr (physical_of_seeds he h.1.2)
          · exact ih h.2 _ ht

def seedGrid (seeds : List (ℕ × ℕ)) (d g : ℕ) (ys : List ℕ) : List ℕ → List GridRow → Bool
  | [], [] => true
  | x::xs, r::rs => seedRow seeds d g x ys r.tags r.physical && seedGrid seeds d g ys xs rs
  | _, _ => false

theorem seedGrid_of_check {forward undo : ℕ → ℕ} {d g : ℕ} {xs ys : List ℕ} {rs : List GridRow} {seeds : List (ℕ × ℕ)}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (he : seeds=anchorSeeds undo d g)
    (good : seedGrid seeds d g ys xs rs=true) : Grid undo d g xs ys := by
  induction xs generalizing rs with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    cases rs with
    | nil => simp [seedGrid] at good
    | cons r rs =>
      simp only [seedGrid,Bool.and_eq_true] at good
      obtain ⟨row,tail⟩ := good
      intro k hk l hl
      rcases List.mem_cons.mp hk with rfl|hk
      · exact seedRow_sound he moves row l hl
      · exact ih tail _ hk _ hl

end CoverFive.Finite.R2Composite
