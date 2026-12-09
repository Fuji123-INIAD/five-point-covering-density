import CoverFive.R2Composite

namespace CoverFive.Finite.R2Composite

/-- Undone coordinates for the specific first-coordinate `g*j`. Choosing a
single certified transport for each first coordinate avoids duplicating the
lifts by every element of its stabilizer. -/
def liftShape (undo : ℕ → ℕ) (d g k l j : ℕ) : Shape :=
  let a := g*j
  ⟨a,(undo a*k)%d,(undo a*l)%d,d⟩

def Admitted (g : ℕ) (S : Shape) : Prop := 0<S.a ∧ S.a<S.b ∧ S.b<S.c ∧ S.c<S.d ∧
  S.a≤S.d-S.c ∧ Nat.gcd S.a S.d=g ∧ content S.a S.b S.c S.d=1

instance (g : ℕ) (S : Shape) : Decidable (Admitted g S) := by unfold Admitted; infer_instance

def LiftSpan (undo : ℕ → ℕ) (d g k l lo hi : ℕ) : Prop := ∀ j, lo≤j → j<hi →
  Admitted g (liftShape undo d g k l j) → PeriodicBound (liftShape undo d g k l j).points

def Physical (undo : ℕ → ℕ) (d g k l : ℕ) := LiftSpan undo d g k l 0 (d/g+1)

def MixedPair (undo : ℕ → ℕ) (d g k l : ℕ) : Prop :=
  (∃ t, pairTest d g k l t=true) ∨ Physical undo d g k l

def MixedClass (undo : ℕ → ℕ) (d g : ℕ) : Prop := ∀ k, 0<k → k<d → k≠g →
  ∀ l, 0<l → l<d → l≠g →
  fourPass d g k=true ∨ fourPass d g l=true ∨ MixedPair undo d g k l

theorem mixedClass_of_checks {d g : ℕ} {undo : ℕ → ℕ} (first : ℕ → ℕ) (bad : List ℕ)
    (single : Holds (firstTest d g bad first) 0 d)
    (pairs : ∀ k∈bad, ∀ l∈bad, MixedPair undo d g k l) : MixedClass undo d g := by
  intro k hk hkd hkg l hl hld hlg
  have test (x : ℕ) (hx : 0<x) (hxd : x<d) (hxg : x≠g) : x∈bad ∨ fourPass d g x=true := by
    have h := single x (Nat.zero_le _) hxd
    simp only [firstTest,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with hs | hz | he | hm
    · exact Or.inr (shortPass_sound hs)
    · omega
    · contradiction
    · exact Or.inl hm
  rcases test k hk hkd hkg with hm|hs
  · rcases test l hl hld hlg with hn|ht
    · exact Or.inr (Or.inr (pairs k hm l hn))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hs

theorem mixed_classes_of_divisors {d : ℕ} {ds : List ℕ} {undo : ℕ → ℕ}
    (complete : (List.range d).all (fun g => decide (g=0 ∨ ¬ g ∣ d ∨ g∈ds)) = true)
    (verified : ∀ g∈ds, MixedClass undo d g) : ∀ g, 0<g → g<d → g∣d → MixedClass undo d g := by
  intro g hg hgd hdiv
  have h := List.all_eq_true.mp complete g (List.mem_range.mpr hgd)
  exact verified g (by simpa [Nat.ne_of_gt hg,hdiv] using h)

/-- Each physical input is accounted for, including weak-reflection ties.
The inverse is used solely to recover actual coordinates. No five-point
periodic covering is pulled back across a modular multiplication. -/
theorem all_of_mixed_classes {d : ℕ} (forward undo : ℕ → ℕ)
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (classes : ∀ g, 0<g → g<d → g ∣ d → MixedClass undo d g)
    {S : Shape} (hD : S.d=d) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d)
    (hp : content S.a S.b S.c S.d=1) (gap : S.a≤S.d-S.c) : PeriodicBound S.points := by
  have hd : 0<d := by omega
  have had : S.a<d := by omega
  have hr : (RowTransport.mk (forward S.a) (undo S.a)).Valid d S.a := by
    have h := moves S.a (Nat.zero_le _) had
    simpa [Nat.ne_of_gt ha] using h
  let g := Nat.gcd S.a d
  let k := (forward S.a*S.b)%d
  let l := (forward S.a*S.c)%d
  have hg : (forward S.a*S.a)%d=g := hr.2
  have ar : (undo S.a*g)%d=S.a := by
    rw [←hg]
    exact restore hr.1 had
  have br : (undo S.a*k)%d=S.b := restore hr.1 (by omega)
  have cr : (undo S.a*l)%d=S.c := restore hr.1 (by omega)
  have k0 : 0<k := by
    apply Nat.pos_of_ne_zero
    intro e
    simp only [e,Nat.mul_zero,Nat.zero_mod] at br
    omega
  have l0 : 0<l := by
    apply Nat.pos_of_ne_zero
    intro e
    simp only [e,Nat.mul_zero,Nat.zero_mod] at cr
    omega
  have kg : k≠g := by intro h; rw [h] at br; omega
  have lg : l≠g := by intro h; rw [h] at cr; omega
  have kl : k≠l := by intro h; rw [h] at br; omega
  have hprim : content g k l d=1 := primitive_restored ar br cr (by simpa only [←hD] using hp)
  have hg0 : 0<g := Nat.gcd_pos_of_pos_left d ha
  have hit := classes g hg0 ((Nat.gcd_le_left d ha).trans_lt had) (Nat.gcd_dvd_right S.a d)
    k k0 (Nat.mod_lt _ hd) kg l l0 (Nat.mod_lt _ hd) lg
  have pass (q : fourPass d S.a S.b=true ∨ fourPass d S.a S.c=true ∨ fourPass d S.b S.c=true) :
      PeriodicBound S.points := by
    apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  rcases hit with h|h|(⟨t,ht⟩|phys)
  · exact pass (Or.inl (fourPass_of_scaled hd (forward S.a) (by rwa [hg])))
  · exact pass (Or.inr (Or.inl (fourPass_of_scaled hd (forward S.a) (by rwa [hg]))))
  · have hc : shortPass d k l t=true := by simpa [pairTest,kl,hprim] using ht
    exact pass (Or.inr (Or.inr (fourPass_of_scaled hd (forward S.a) (shortPass_sound hc))))
  · obtain ⟨j,hj⟩ := Nat.gcd_dvd_left S.a d
    change S.a=g*j at hj
    have hjbound : j≤d/g := (Nat.le_div_iff_mul_le hg0).mpr (by rw [Nat.mul_comm,←hj]; omega)
    have hshape : liftShape undo d g k l j=S := by
      change Shape.mk (g*j) ((undo (g*j)*k)%d) ((undo (g*j)*l)%d) d=S
      rw [←hj,br,cr,←hD]
    have bound := phys j (Nat.zero_le _) (by omega)
    rw [hshape] at bound
    apply bound
    exact ⟨ha,hab,hbc,hcd,gap,by rw [hD],hp⟩

/-- Each set of exceptional neighbors is checked against the entire input
list. Packed numeric slopes can also establish that a pair is nonprimitive. -/
def mixedRowCheck (d g k : ℕ) (raw : List ℕ) : List ℕ → ℕ → Bool
  | [], data => data==0
  | l::ls, data => (pairTest d g k l (data%4096) || decide (l∈raw)) &&
      mixedRowCheck d g k raw ls (data/4096)

theorem mixedRow_sound {undo : ℕ → ℕ} {d g k : ℕ} {raw ls : List ℕ} {data : ℕ}
    (h : mixedRowCheck d g k raw ls data=true) (terminal : ∀ l∈raw, Physical undo d g k l) :
    ∀ l∈ls, MixedPair undo d g k l := by
  induction ls generalizing data with
  | nil => simp
  | cons a ls ih =>
    simp only [mixedRowCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · rcases h.1 with hs|he
      · exact Or.inl ⟨_,hs⟩
      · exact Or.inr (terminal _ he)
    · exact ih h.2 l hl

def MixedRows (undo : ℕ → ℕ) (d g : ℕ) (bad rows : List ℕ) : Prop :=
  ∀ k∈rows, ∀ l∈bad, MixedPair undo d g k l

theorem mixedRows_nil (undo : ℕ → ℕ) (d g : ℕ) (bad : List ℕ) : MixedRows undo d g bad [] := by
  intro k hk
  simp at hk

theorem mixedRows_cons {undo : ℕ → ℕ} {d g k : ℕ} {bad rows : List ℕ}
    (h : ∀ l∈bad, MixedPair undo d g k l) (hs : MixedRows undo d g bad rows) :
    MixedRows undo d g bad (k::rows) := by
  intro x hx l hl
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h l hl
  · exact hs x hx l hl

/-- Compact physical records. A 14-bit tag below 4096 is a slope for the
first three interior coordinates. The next 4096 tags encode the other
non-outer four-subset. Tag 8192 carries an exact positive archive (q, mask)
using 7 + 64 further bits, sufficient for every archived center set. -/
def physTag (z : ℕ) := z%16384

def physMask (z : ℕ) : Mask := ⟨(z/16384)%128,(z/2097152)%2^64⟩

def recordPass (S : Shape) (z : ℕ) : Bool :=
  let tag := physTag z
  if tag<4096 then shortPass S.c S.a S.b tag
  else if tag<8192 then shortPass (S.d-S.a) (S.b-S.a) (S.c-S.a) (tag-4096)
  else (tag==8192) && decide (physMask z).Valid && covered (physMask z) S

def nextRecord (z : ℕ) := z >>> (if physTag z<8192 then 14 else 85)

theorem recordPass_sound {g z : ℕ} {S : Shape} (hs : Admitted g S)
    (h : recordPass S z=true) : PeriodicBound S.points := by
  unfold recordPass at h
  dsimp only at h
  split at h
  next =>
    apply sieve_sound hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
    simp only [sieve,Bool.or_eq_true]
    exact Or.inr (shortPass_sound h)
  next =>
    split at h
    next =>
      apply sieve_sound hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
      simp only [sieve,Bool.or_eq_true]
      exact Or.inl (Or.inl (Or.inl (Or.inl (shortPass_sound h))))
    next =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact covered_sound h.1.2 h.2

def physicalRecords : List Shape → ℕ → Bool
  | [],data => data==0
  | S::ss,data => recordPass S data && physicalRecords ss (nextRecord data)

private theorem records_sound {g data : ℕ} {ss : List Shape} (h : physicalRecords ss data=true) :
    ∀ S∈ss, Admitted g S → PeriodicBound S.points := by
  induction ss generalizing data with
  | nil => simp
  | cons a ss ih =>
    intro S hS hs
    simp only [physicalRecords,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hS with rfl|ht
    · exact recordPass_sound hs h.1
    · exact ih h.2 S ht hs

def fiber (undo : ℕ → ℕ) (d g k l lo hi : ℕ) : List Shape :=
  ((List.range (hi-lo)).map fun i => liftShape undo d g k l (lo+i)).filter fun S => decide (Admitted g S)

theorem liftSpan_of_records {undo : ℕ → ℕ} {d g k l lo hi data : ℕ}
    (ok : physicalRecords (fiber undo d g k l lo hi) data=true) :
    LiftSpan undo d g k l lo hi := by
  intro j hj hj' hs
  apply records_sound ok _ _ hs
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨j-lo,List.mem_range.mpr (by omega),?_⟩,by simpa using hs⟩
  simp only [Nat.add_sub_of_le hj]

theorem liftSpan_join {undo : ℕ → ℕ} {d g k l lo mid hi : ℕ}
    (left : LiftSpan undo d g k l lo mid) (right : LiftSpan undo d g k l mid hi) :
    LiftSpan undo d g k l lo hi := by
  intro j hj hj'
  by_cases hm : j<mid
  · exact left j hj hm
  · exact right j (by omega) hj'

end CoverFive.Finite.R2Composite
