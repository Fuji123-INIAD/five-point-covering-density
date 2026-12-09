import CoverFive.R2SignedClasses

namespace CoverFive.Finite.R2Composite

/-- A modular certificate, before choosing which of the three physical
interior coordinates will be placed in its gcd class. -/
def ModularHit (d a b c : ℕ) : Prop := fourPass d a b=true ∨ fourPass d a c=true ∨
  fourPass d b c=true ∨ ∃ t, signedShort d a b c t=true

def MinClass (d g : ℕ) : Prop := ∀ k, 0<k → k<d → k≠g → g≤Nat.gcd k d →
  ∀ l, 0<l → l<d → l≠g → g≤Nat.gcd l d → k≠l → content g k l d=1 → ModularHit d g k l

private theorem pass_swap {d a b : ℕ} (h : fourPass d b a=true) : fourPass d a b=true := by
  obtain ⟨t,ht,hn,hw⟩ := fourPass_iff.mp h
  exact fourPass_iff.mpr ⟨t,ht,Ne.symm hn,by rwa [max_comm]⟩

private theorem swapAB {d a b c : ℕ} (h : ModularHit d b a c) : ModularHit d a b c := by
  rcases h with h|h|h|⟨t,h⟩
  · exact Or.inl (pass_swap h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inr ⟨t,?_⟩))
    simpa only [signedShort,or_comm,or_left_comm,or_assoc,max_assoc,max_left_comm,max_comm,
      min_assoc,min_left_comm,min_comm] using h

private theorem swapAC {d a b c : ℕ} (h : ModularHit d c b a) : ModularHit d a b c := by
  rcases h with h|h|h|⟨t,h⟩
  · exact Or.inr (Or.inr (Or.inl (pass_swap h)))
  · exact Or.inr (Or.inl (pass_swap h))
  · exact Or.inl (pass_swap h)
  · refine Or.inr (Or.inr (Or.inr ⟨t,?_⟩))
    simpa only [signedShort,or_comm,or_left_comm,or_assoc,max_assoc,max_left_comm,max_comm,
      min_assoc,min_left_comm,min_comm] using h

private theorem gcd_le_scaled (d x u : ℕ) (hd : 0<d) :
    Nat.gcd x d ≤ Nat.gcd ((u*x)%d) d := by
  have h := Nat.gcd_dvd_right x d
  have pos : 0<Nat.gcd ((u*x)%d) d := by rw [Nat.gcd_comm]; exact Nat.gcd_pos_of_pos_left _ hd
  apply Nat.le_of_dvd pos
  exact Nat.dvd_gcd (((Nat.mod_modEq (u*x) d).dvd_iff h).mpr
    ((Nat.gcd_dvd_left x d).trans (dvd_mul_left _ _))) h

private theorem gcd_left_exchange (a b c : ℕ) : Nat.gcd a (Nat.gcd b c) = Nat.gcd b (Nat.gcd a c) := by
  rw [←Nat.gcd_assoc,Nat.gcd_comm a b,Nat.gcd_assoc]

private theorem place_pivot {d a b c : ℕ}
    (classes : ∀ g, 0<g → g<d → g ∣ d → MinClass d g)
    (ha : 0<a) (had : a<d) (hb : 0<b) (hbd : b<d) (hc : 0<c) (hcd : c<d)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hp : content a b c d=1)
    (hminb : Nat.gcd a d ≤ Nat.gcd b d) (hminc : Nat.gcd a d ≤ Nat.gcd c d) :
    ModularHit d a b c := by
  have hd : 0<d := by omega
  obtain ⟨r,_,_,hr⟩ := gcd_transport_exists ha had
  let g := Nat.gcd a d
  let k := (r.forward*b)%d
  let l := (r.forward*c)%d
  have hg : (r.forward*a)%d=g := hr.2
  have ar : (r.undo*g)%d=a := by rw [←hg]; exact restore hr.1 had
  have br : (r.undo*k)%d=b := restore hr.1 hbd
  have cr : (r.undo*l)%d=c := restore hr.1 hcd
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
  have h := classes g (Nat.gcd_pos_of_pos_left d ha) ((Nat.gcd_le_left d ha).trans_lt had)
    (Nat.gcd_dvd_right a d) k k0 (Nat.mod_lt _ hd) kg (hminb.trans (gcd_le_scaled d b r.forward hd))
    l l0 (Nat.mod_lt _ hd) lg (hminc.trans (gcd_le_scaled d c r.forward hd)) kl
    (primitive_restored ar br cr hp)
  rcases h with h|h|h|⟨t,h⟩
  · exact Or.inl (fourPass_of_scaled hd r.forward (by rwa [hg]))
  · exact Or.inr (Or.inl (fourPass_of_scaled hd r.forward (by rwa [hg])))
  · exact Or.inr (Or.inr (Or.inl (fourPass_of_scaled hd r.forward h)))
  · refine Or.inr (Or.inr (Or.inr ⟨t*r.forward,?_⟩))
    rw [← signedShort_scaled d r.forward,hg]
    exact h

/-- Only a minimum-gcd interior coordinate is normalized. The physical five
points retain their original order, and the output is still a certificate for
that integer set. All choices in a gcd tie give valid normalizations. -/
theorem all_of_min_classes {d : ℕ} (classes : ∀ g, 0<g → g<d → g∣d → MinClass d g)
    {S : Shape} (hD : S.d=d) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d)
    (hp : content S.a S.b S.c S.d=1) : PeriodicBound S.points := by
  have prim : content S.a S.b S.c d=1 := by rwa [←hD]
  have h : ModularHit d S.a S.b S.c := by
    by_cases amin : Nat.gcd S.a d≤Nat.gcd S.b d ∧ Nat.gcd S.a d≤Nat.gcd S.c d
    · exact place_pivot classes ha (by omega) (by omega) (by omega) (by omega) (by omega)
        hab.ne (hab.trans hbc).ne hbc.ne prim amin.1 amin.2
    by_cases bmin : Nat.gcd S.b d≤Nat.gcd S.c d
    · apply swapAB
      apply place_pivot classes <;> first | assumption | omega |
        simpa only [content,Nat.gcd_assoc,gcd_left_exchange,Nat.gcd_comm] using prim
    · apply swapAC
      apply place_pivot classes <;> first | assumption | omega |
        simpa only [content,Nat.gcd_assoc,gcd_left_exchange,Nat.gcd_comm] using prim
  rcases h with h|h|h|⟨t,h⟩
  · apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  · apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  · apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  · apply signedShort_sound ha hab hbc hcd (t:=t)
    rwa [hD]

def minFirstTest (d g : ℕ) (bad : List ℕ) (first : ℕ → ℕ) (k : ℕ) : Bool :=
  decide (Nat.gcd k d<g) || firstTest d g bad first k

theorem minClass_of_checks {d g : ℕ} (first : ℕ → ℕ) (bad : List ℕ)
    (single : Holds (minFirstTest d g bad first) 0 d)
    (pair : ∀ k∈bad, ∀ l∈bad, ∃ t, terminalTest d g k l t=true) : MinClass d g := by
  intro k hk hkd hkg hmg l hl hld hlg hml hkl hp
  have test (x : ℕ) (hx : 0<x) (hxd : x<d) (hxg : x≠g) (hm : g≤Nat.gcd x d) :
      x∈bad ∨ fourPass d g x=true := by
    have h := single x (Nat.zero_le _) hxd
    simp only [minFirstTest,firstTest,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with he | hs | hz | he | ht
    · omega
    · exact Or.inr (shortPass_sound hs)
    · omega
    · contradiction
    · exact Or.inl ht
  rcases test k hk hkd hkg hmg with hkb|hs
  · rcases test l hl hld hlg hml with hlb|ht
    · obtain ⟨t,h⟩ := pair k hkb l hlb
      unfold terminalTest at h
      split at h
      · exact Or.inr (Or.inr (Or.inl (shortPass_sound (by simpa [pairTest,hkl,hp] using h))))
      · exact Or.inr (Or.inr (Or.inr ⟨_,h⟩))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hs

theorem minClasses_of_divisors {d : ℕ} {ds : List ℕ}
    (complete : (List.range d).all (fun g => decide (g=0 ∨ ¬g∣d ∨ g∈ds))=true)
    (verified : ∀ g∈ds, MinClass d g) : ∀ g, 0<g → g<d → g∣d → MinClass d g := by
  intro g hg hgd hdiv
  have h := List.all_eq_true.mp complete g (List.mem_range.mpr hgd)
  exact verified g (by simpa [Nat.ne_of_gt hg,hdiv] using h)

/-- If the gcd labels of two other coordinates cannot make a primitive
triple together with the minimum g, this whole class is impossible. -/
theorem minClass_impossible {d g : ℕ} {ds : List ℕ}
    (complete : (List.range d).all (fun z => decide (z=0 ∨ ¬z∣d ∨ z∈ds))=true)
    (empty : ds.all (fun u => ds.all fun v => decide
      (g≤u → g≤v → Nat.gcd g (Nat.gcd u v)≠1))=true) : MinClass d g := by
  intro k hk hkd _ hmg l hl hld _ hml _ hp
  have label (x : ℕ) (hx : 0<x) (hxd : x<d) : Nat.gcd x d ∈ ds := by
    have comp := List.all_eq_true.mp complete (Nat.gcd x d)
      (List.mem_range.mpr ((Nat.gcd_le_left d hx).trans_lt hxd))
    simpa [Nat.ne_of_gt (Nat.gcd_pos_of_pos_left d hx),Nat.gcd_dvd_right x d] using comp
  let z := Nat.gcd g (Nat.gcd (Nat.gcd k d) (Nat.gcd l d))
  have zg : z∣g := Nat.gcd_dvd_left _ _
  have zkl : z∣Nat.gcd (Nat.gcd k d) (Nat.gcd l d) := Nat.gcd_dvd_right _ _
  have zk := zkl.trans (Nat.gcd_dvd_left _ _)
  have zl := zkl.trans (Nat.gcd_dvd_right _ _)
  have one : z∣content g k l d := Nat.dvd_gcd (Nat.dvd_gcd
    (Nat.dvd_gcd zg (zk.trans (Nat.gcd_dvd_left k d))) (zl.trans (Nat.gcd_dvd_left l d)))
    (zk.trans (Nat.gcd_dvd_right k d))
  rw [hp] at one
  have no := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp empty _ (label k hk hkd)) _ (label l hl hld))
  exact (no hmg hml (Nat.dvd_antisymm one (one_dvd z))).elim

end CoverFive.Finite.R2Composite
