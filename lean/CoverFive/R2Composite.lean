import CoverFive.FiniteCompositeOrbit

namespace CoverFive.Finite.R2Composite

/-- Primitive integer coordinates, after a choice of modular representatives. -/
def content (a b c d : ℕ) : ℕ := Nat.gcd (Nat.gcd (Nat.gcd a b) c) d

theorem restore {d u v x : ℕ} (hinv : v*u ≡ 1 [MOD d]) (hx : x<d) :
    (v*((u*x)%d))%d = x := by
  calc
    _ = (v*(u*x))%d := (Nat.mod_modEq (u*x) d).mul_left v
    _ = ((v*u)*x)%d := by rw [Nat.mul_assoc]
    _ = (1*x)%d := hinv.mul_right x
    _ = x := by rw [one_mul,Nat.mod_eq_of_lt hx]

/-- A common divisor of the normalized coordinates and modulus divides the
original coordinates. This permits rejecting nonprimitive modular triangles
before enumerating any of their physical lifts. -/
theorem primitive_restored {d a b c g k l v : ℕ}
    (ha : (v*g)%d=a) (hb : (v*k)%d=b) (hc : (v*l)%d=c)
    (hp : content a b c d = 1) : content g k l d = 1 := by
  let z := content g k l d
  have zd : z ∣ d := Nat.gcd_dvd_right _ _
  have z3 : z ∣ Nat.gcd (Nat.gcd g k) l := Nat.gcd_dvd_left _ _
  have z2 := z3.trans (Nat.gcd_dvd_left _ _)
  have fromMod (i : ℕ) (h : z ∣ i) : z ∣ (v*i)%d :=
    ((Nat.mod_modEq (v*i) d).dvd_iff zd).mpr (h.trans (dvd_mul_left _ _))
  have za := fromMod g (z2.trans (Nat.gcd_dvd_left _ _))
  have zb := fromMod k (z2.trans (Nat.gcd_dvd_right _ _))
  have zc := fromMod l (z3.trans (Nat.gcd_dvd_right _ _))
  rw [ha] at za
  rw [hb] at zb
  rw [hc] at zc
  have h : z ∣ content a b c d := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd za zb) zc) zd
  rw [hp] at h
  exact Nat.dvd_antisymm h (one_dvd z)

/-- The three modular pairs suffice for this gcd class when the normalized
triangle is primitive, its labels are distinct, and neither is zero. -/
def ClassCovered (d g : ℕ) : Prop := ∀ k, 0<k → k<d → k≠g →
  ∀ l, 0<l → l<d → l≠g → k≠l → content g k l d=1 →
  fourPass d g k=true ∨ fourPass d g l=true ∨ fourPass d k l=true

/-- Each positive proper divisor of the diameter indexes a complete modular
orbit of the first coordinate (including nonunits). Pulling a successful
slope back to the original four integers gives a cover of the physical set. -/
theorem all_of_classes {d : ℕ}
    (classes : ∀ g, 0<g → g<d → g ∣ d → ClassCovered d g)
    {S : Shape} (hD : S.d=d) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) (hprim : content S.a S.b S.c S.d=1) :
    PeriodicBound S.points := by
  have hd : 0<d := by omega
  have had : S.a<d := by omega
  obtain ⟨r,_,_,hr⟩ := gcd_transport_exists ha had
  let g := Nat.gcd S.a d
  let k := (r.forward*S.b)%d
  let l := (r.forward*S.c)%d
  have hg : (r.forward*S.a)%d=g := hr.2
  have ar : (r.undo*g)%d=S.a := by
    rw [← hg]
    exact restore hr.1 had
  have br : (r.undo*k)%d=S.b := restore hr.1 (by omega)
  have cr : (r.undo*l)%d=S.c := restore hr.1 (by omega)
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
  have hp : content g k l d=1 := primitive_restored ar br cr (by simpa only [← hD] using hprim)
  have hit := classes g (Nat.gcd_pos_of_pos_left d ha) ((Nat.gcd_le_left d ha).trans_lt had)
    (Nat.gcd_dvd_right S.a d) k k0 (Nat.mod_lt _ hd) kg l l0 (Nat.mod_lt _ hd) lg kl hp
  apply sieve_sound ha hab hbc hcd
  simp only [sieve,Bool.or_eq_true,hD]
  rcases hit with hk|hl|hkl
  · exact Or.inl (Or.inr (fourPass_of_scaled hd r.forward (by rwa [hg])))
  · exact Or.inl (Or.inl (Or.inr (fourPass_of_scaled hd r.forward (by rwa [hg]))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (fourPass_of_scaled hd r.forward hkl))))

/-- Closed interval on the left and open interval on the right. A short proof
of each interval permits kernel reduction to release temporary slope terms. -/
def Holds (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ x, lo≤x → x<hi → f x=true

theorem holds_of_check {f : ℕ → Bool} {lo hi : ℕ}
    (ok : (List.range (hi-lo)).all (fun i => f (lo+i)) = true) : Holds f lo hi := by
  intro x hx hx'
  have h := List.all_eq_true.mp ok (x-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hx] using h

theorem holds_join {f : ℕ → Bool} {lo mid hi : ℕ}
    (l : Holds f lo mid) (r : Holds f mid hi) : Holds f lo hi := by
  intro x hx hx'
  by_cases hm : x<mid
  · exact l x hx hm
  · exact r x (by omega) hx'

def firstTest (d g : ℕ) (bad : List ℕ) (first : ℕ → ℕ) (k : ℕ) : Bool :=
  shortPass d g k (first k) || decide (k=0 ∨ k=g ∨ k∈bad)

def pairTest (d g k l t : ℕ) : Bool :=
  shortPass d k l t || decide (k=l ∨ content g k l d≠1)

/-- One denominator and gcd class have two independently checked stages.
The proposed exception list may contain extra entries. No completeness claim
from the data producer is used. -/
theorem class_of_checks {d g : ℕ} (first : ℕ → ℕ) (bad : List ℕ)
    (single : Holds (firstTest d g bad first) 0 d)
    (pair : ∀ k ∈ bad, ∀ l ∈ bad, ∃ t, pairTest d g k l t=true) : ClassCovered d g := by
  intro k hk hkd hkg l hl hld hlg hkl hp
  have test (x : ℕ) (hx : 0<x) (hxd : x<d) (hxg : x≠g) : x∈bad ∨ fourPass d g x=true := by
    have h := single x (Nat.zero_le _) hxd
    simp only [firstTest,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with hs | hz | he | hm
    · exact Or.inr (shortPass_sound hs)
    · omega
    · contradiction
    · exact Or.inl hm
  rcases test k hk hkd hkg with hkb|hs
  · rcases test l hl hld hlg with hlb|ht
    · obtain ⟨t,h⟩ := pair k hkb l hlb
      exact Or.inr (Or.inr (shortPass_sound (by simpa [pairTest,hkl,hp] using h)))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hs

/-- The kernel reads the proposed slope paired with each label. Both lists
must end together, so truncated records cannot silently skip exceptions. -/
def checkPairs (d g k : ℕ) : List ℕ → ℕ → Bool
  | [], data => data==0
  | l::ls, data => pairTest d g k l (data%4096) && checkPairs d g k ls (data/4096)

theorem checkPairs_sound {d g k : ℕ} {ls : List ℕ} {data : ℕ}
    (h : checkPairs d g k ls data=true) : ∀ l∈ls, ∃ t, pairTest d g k l t=true := by
  induction ls generalizing data with
  | nil => simp
  | cons a ls ih =>
    simp only [checkPairs,Bool.and_eq_true] at h
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact ⟨_,h.1⟩
    · exact ih h.2 l hl

/-- Assemble row-by-row certification without expanding a large disjunction of
literal equalities. The outer list enumerates the first exceptional label. -/
def PairRows (d g : ℕ) (bad rows : List ℕ) : Prop :=
  ∀ k∈rows, ∀ l∈bad, ∃ t, pairTest d g k l t=true

theorem pairRows_nil (d g : ℕ) (bad : List ℕ) : PairRows d g bad [] := by
  intro k hk
  simp at hk

theorem pairRows_cons {d g k : ℕ} {bad rows : List ℕ} {data : ℕ}
    (h : checkPairs d g k bad data=true) (hs : PairRows d g bad rows) : PairRows d g bad (k::rows) := by
  intro x hx l hl
  rcases List.mem_cons.mp hx with rfl|hx
  · exact checkPairs_sound h l hl
  · exact hs x hx l hl

theorem classes_of_divisors {d : ℕ} {ds : List ℕ}
    (complete : (List.range d).all (fun g => decide (g=0 ∨ ¬ g ∣ d ∨ g∈ds)) = true)
    (verified : ∀ g∈ds, ClassCovered d g) : ∀ g, 0<g → g<d → g∣d → ClassCovered d g := by
  intro g hg hgd hdiv
  have h := List.all_eq_true.mp complete g (List.mem_range.mpr hgd)
  exact verified g (by simpa [Nat.ne_of_gt hg,hdiv] using h)

end CoverFive.Finite.R2Composite
