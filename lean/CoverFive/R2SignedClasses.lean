import CoverFive.R2Signed

namespace CoverFive.Finite.R2Composite

def SignedClass (d g : ℕ) : Prop := ∀ k, 0<k → k<d → k≠g →
  ∀ l, 0<l → l<d → l≠g → k≠l → content g k l d=1 →
  fourPass d g k=true ∨ fourPass d g l=true ∨ fourPass d k l=true ∨ ∃ t, signedShort d g k l t=true

/-- Each positive proper divisor of the diameter indexes a complete modular
orbit of the first coordinate (including nonunits). Pulling a successful
slope back to the original four integers gives a cover of the physical set. -/
theorem all_of_signed_classes {d : ℕ}
    (classes : ∀ g, 0<g → g<d → g ∣ d → SignedClass d g)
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
  have pass (x : fourPass d S.a S.b=true ∨ fourPass d S.a S.c=true ∨ fourPass d S.b S.c=true) :
      PeriodicBound S.points := by
    apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  rcases hit with h | h | h | ⟨t,h⟩
  · exact pass (Or.inl (fourPass_of_scaled hd r.forward (by rwa [hg])))
  · exact pass (Or.inr (Or.inl (fourPass_of_scaled hd r.forward (by rwa [hg]))))
  · exact pass (Or.inr (Or.inr (fourPass_of_scaled hd r.forward h)))
  · apply signedShort_sound ha hab hbc hcd (t:=t*r.forward)
    rw [hD,←signedShort_scaled d r.forward,hg]
    exact h

def terminalTest (d g k l t : ℕ) : Bool :=
  if t<4096 then pairTest d g k l t else signedShort d g k l (t-4096)

theorem signedClass_of_checks {d g : ℕ} (first : ℕ → ℕ) (bad : List ℕ)
    (single : Holds (firstTest d g bad first) 0 d)
    (pair : ∀ k ∈ bad, ∀ l ∈ bad, ∃ t, terminalTest d g k l t=true) : SignedClass d g := by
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
      unfold terminalTest at h
      split at h
      · exact Or.inr (Or.inr (Or.inl (shortPass_sound (by simpa [pairTest,hkl,hp] using h))))
      · exact Or.inr (Or.inr (Or.inr ⟨_,h⟩))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hs

def checkTerminals (d g k : ℕ) : List ℕ → ℕ → Bool
  | [], data => data==0
  | l::ls, data => terminalTest d g k l (data%8192) && checkTerminals d g k ls (data/8192)

theorem checkTerminals_sound {d g k : ℕ} {ls : List ℕ} {data : ℕ}
    (h : checkTerminals d g k ls data=true) : ∀ l∈ls, ∃ t, terminalTest d g k l t=true := by
  induction ls generalizing data with
  | nil => simp
  | cons a ls ih =>
    simp only [checkTerminals,Bool.and_eq_true] at h
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact ⟨_,h.1⟩
    · exact ih h.2 l hl

/-- Assemble row-by-row certification without expanding a large disjunction of
literal equalities. The outer list enumerates the first exceptional label. -/
def TerminalRows (d g : ℕ) (bad rows : List ℕ) : Prop :=
  ∀ k∈rows, ∀ l∈bad, ∃ t, terminalTest d g k l t=true

theorem terminalRows_nil (d g : ℕ) (bad : List ℕ) : TerminalRows d g bad [] := by
  intro k hk
  simp at hk

theorem terminalRows_cons {d g k : ℕ} {bad rows : List ℕ} {data : ℕ}
    (h : checkTerminals d g k bad data=true) (hs : TerminalRows d g bad rows) : TerminalRows d g bad (k::rows) := by
  intro x hx l hl
  rcases List.mem_cons.mp hx with rfl|hx
  · exact checkTerminals_sound h l hl
  · exact hs x hx l hl

theorem signedClasses_of_divisors {d : ℕ} {ds : List ℕ}
    (complete : (List.range d).all (fun g => decide (g=0 ∨ ¬ g ∣ d ∨ g∈ds)) = true)
    (verified : ∀ g∈ds, SignedClass d g) : ∀ g, 0<g → g<d → g∣d → SignedClass d g := by
  intro g hg hgd hdiv
  have h := List.all_eq_true.mp complete g (List.mem_range.mpr hgd)
  exact verified g (by simpa [Nat.ne_of_gt hg,hdiv] using h)

/-- Each numeric row consumes exactly one listed neighbor. Both input
lists have to end together. Each inner row already checks all neighbors. -/
def grid (d g : ℕ) (bad : List ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | k::ks, n::ns => checkTerminals d g k bad n && grid d g bad ks ns
  | _, _ => false

theorem grid_sound {d g : ℕ} {bad ks data : List ℕ} (h : grid d g bad ks data=true) :
    TerminalRows d g bad ks := by
  induction ks generalizing data with
  | nil => exact terminalRows_nil _ _ _
  | cons k ks ih =>
    cases data with
    | nil => simp [grid] at h
    | cons n ns =>
      simp only [grid,Bool.and_eq_true] at h
      exact terminalRows_cons h.1 (ih h.2)

theorem append_rows {d g : ℕ} {bad a b : List ℕ}
    (ha : TerminalRows d g bad a) (hb : TerminalRows d g bad b) :
    TerminalRows d g bad (a++b) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (ha k) (hb k)

end CoverFive.Finite.R2Composite
