import CoverFive.FiniteOrbit
import CoverFive.FiniteBlock

namespace CoverFive.Finite

/-- Original ordered triples obtained from a pair of normalized ratios.
Their five-point covers are always checked after returning to the integers. -/
def physicalLifts (d k l : ℕ) : List Shape :=
  (List.range d).filterMap fun a =>
    let b := (a*k)%d
    let c := (a*l)%d
    if 0<a ∧ a<b ∧ b<c then some ⟨a,b,c,d⟩ else none

theorem mem_physicalLifts {d k l a : ℕ} (ha : 0<a) (had : a<d)
    (hab : a<(a*k)%d) (hbc : (a*k)%d<(a*l)%d) :
    (Shape.mk a ((a*k)%d) ((a*l)%d) d) ∈ physicalLifts d k l := by
  unfold physicalLifts
  apply List.mem_filterMap.mpr
  exact ⟨a,List.mem_range.mpr had,by simp [ha,hab,hbc]⟩

private theorem restore {d u a x : ℕ} (hu : (u*a)%d=1) (hx : x<d) :
    (a*((u*x)%d))%d=x := by
  calc
    _ = (a*(u*x))%d := (Nat.mod_modEq (u*x) d).mul_left a
    _ = ((u*a)*x)%d := by rw [Nat.mul_comm u a,Nat.mul_assoc]
    _ = (((u*a)%d)*x)%d := ((Nat.mod_modEq (u*a) d).mul_right x).symm
    _ = x := by rw [hu,one_mul,Nat.mod_eq_of_lt hx]

/-- The exceptional pairs only over-approximate the failed modular triples.
Every original lift of an exceptional pair must independently have a periodic
cover. Each passing slope is pulled back to the original endpoints. -/
theorem all_of_mixed_ratios (d : ℕ) (hd : 0<d)
    (unit : ∀ x, 0<x → x<d → ∃ u, (u*x)%d=1)
    (bad : List ℕ)
    (first : ∀ k, 0<k → k<d → k≠1 → k∈bad ∨ fourPass d 1 k=true)
    (raw : List (ℕ × ℕ))
    (cross : ∀ k∈bad, ∀ l∈bad, k≠l → (k,l)∈raw ∨ fourPass d k l=true)
    (lifts : ∀ k l, (k,l)∈raw → ∀ S∈physicalLifts d k l, PeriodicBound S.points)
    {S : Shape} (hD : S.d=d) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  obtain ⟨u,hu⟩ := unit S.a ha (by omega)
  let B := (u*S.b)%d
  let C := (u*S.c)%d
  have hB : B<d := Nat.mod_lt _ hd
  have hC : C<d := Nat.mod_lt _ hd
  have rb : (S.a*B)%d=S.b := restore hu (by omega)
  have rc : (S.a*C)%d=S.c := restore hu (by omega)
  have hA : S.a%d=S.a := Nat.mod_eq_of_lt (by omega)
  have b₀ : 0<B := by
    apply Nat.pos_of_ne_zero
    intro he
    exact (ha.trans hab).ne' (by simpa only [he,Nat.mul_zero,Nat.zero_mod] using rb.symm)
  have c₀ : 0<C := by
    apply Nat.pos_of_ne_zero
    intro he
    exact ((ha.trans hab).trans hbc).ne' (by simpa only [he,Nat.mul_zero,Nat.zero_mod] using rc.symm)
  have b₁ : B≠1 := fun he => hab.ne (by simpa only [he,Nat.mul_one,hA] using rb)
  have c₁ : C≠1 := fun he => (hab.trans hbc).ne (by simpa only [he,Nat.mul_one,hA] using rc)
  have bc : B≠C := by intro e; rw [e] at rb; omega
  have pass (q : fourPass d S.a S.b=true ∨ fourPass d S.a S.c=true ∨ fourPass d S.b S.c=true) :
      PeriodicBound S.points := by
    apply sieve_sound ha hab hbc hcd
    simp only [sieve,Bool.or_eq_true,hD]
    tauto
  rcases first B b₀ hB b₁ with hb | hb
  · rcases first C c₀ hC c₁ with hc | hc
    · rcases cross B hb C hc bc with he | hp
      · apply lifts B C he S
        have hm := mem_physicalLifts (d:=d) (k:=B) (l:=C) ha (by omega)
          (by rwa [rb]) (by rwa [rb,rc])
        rw [rb,rc] at hm
        simpa only [← hD] using hm
      · exact pass (Or.inr (Or.inr (fourPass_of_scaled hd u hp)))
    · exact pass (Or.inr (Or.inl (fourPass_of_scaled hd u (by simpa only [hu] using hc))))
  · exact pass (Or.inl (fourPass_of_scaled hd u (by simpa only [hu] using hb)))

end CoverFive.Finite
