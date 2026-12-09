import CoverFive.FiniteSieve
import Mathlib.Data.Nat.ModEq

namespace CoverFive.Finite

private theorem cohere (d t u s : ℕ) :
    (((t*u)%d)*s)%d = (t*((u*s)%d))%d := by
  calc
    _ = (t*u*s)%d := (Nat.mod_modEq (t*u) d).mul_right s
    _ = (t*(u*s))%d := by rw [Nat.mul_assoc]
    _ = _ := ((Nat.mod_modEq (u*s) d).mul_left t).symm

/-- Scale all residue labels by u in the search for a passing four-subset.
Only the slope data move. The conclusion is about the original integers. -/
theorem fourPass_of_scaled {d x y : ℕ} (hd : 0<d) (u : ℕ)
    (h : fourPass d ((u*x)%d) ((u*y)%d) = true) : fourPass d x y = true := by
  obtain ⟨t,_,hne,hw⟩ := fourPass_iff.mp h
  apply fourPass_iff.mpr
  exact ⟨(t*u)%d,Nat.mod_lt _ hd,by rw [cohere,cohere]; exact hne,
    by rw [cohere,cohere]; exact hw⟩

/-- A witness can be checked in constant arithmetic operations. -/
def shortPass (d x y t : ℕ) : Bool := decide (t<d) && slopePass d x y t

theorem shortPass_sound {d x y t : ℕ} (h : shortPass d x y t = true) : fourPass d x y = true := by
  apply fourPass_iff.mpr
  refine ⟨t,?_⟩
  simpa [shortPass,slopePass] using h

private theorem recover_unit {d u x k : ℕ} (hinv : (u*x)%d=1) (hk : k<d) :
    (x*((u*k)%d))%d = k := by
  calc
    _ = (((x*u)%d)*k)%d := (cohere d x u k).symm
    _ = k := by rw [Nat.mul_comm x u,hinv,one_mul,Nat.mod_eq_of_lt hk]

/-- Exact reduction of all ordered original triples: after normalizing x to
1, either one incident pair passes, or the edge between the two members of
the small exceptional ratio list passes. No transformations of integer
covering density, and no claims of catalogue completeness, are used here. -/
theorem all_of_ratio_certificate (d : ℕ) (hd : 0<d)
    (unit : ∀ x, 0<x → x<d → ∃ u, (u*x)%d=1)
    (bad : List ℕ)
    (first : ∀ k, 0<k → k<d → k≠1 → k∈bad ∨ fourPass d 1 k=true)
    (cross : ∀ k∈bad, ∀ l∈bad, k≠l → fourPass d k l=true)
    {S : Shape} (hD : S.d=d) (ha : 0<S.a) (hab : S.a<S.b)
    (hbc : S.b<S.c) (hcd : S.c<S.d) : PeriodicBound S.points := by
  obtain ⟨u,hu⟩ := unit S.a ha (by omega)
  let B := (u*S.b)%d
  let C := (u*S.c)%d
  have hB : B<d := Nat.mod_lt _ hd
  have hC : C<d := Nat.mod_lt _ hd
  have rb : (S.a*B)%d=S.b := recover_unit hu (by omega)
  have rc : (S.a*C)%d=S.c := recover_unit hu (by omega)
  have hA : S.a%d=S.a := Nat.mod_eq_of_lt (by omega)
  have b₀ : 0<B := by
    apply Nat.pos_of_ne_zero
    intro he
    exact (ha.trans hab).ne' (by simpa only [he, Nat.mul_zero, Nat.zero_mod] using rb.symm)
  have c₀ : 0<C := by
    apply Nat.pos_of_ne_zero
    intro he
    exact ((ha.trans hab).trans hbc).ne' (by simpa only [he, Nat.mul_zero, Nat.zero_mod] using rc.symm)
  have b₁ : B≠1 := fun he =>
    hab.ne (by simpa only [he, Nat.mul_one, hA] using rb)
  have c₁ : C≠1 := fun he =>
    (hab.trans hbc).ne (by simpa only [he, Nat.mul_one, hA] using rc)
  have bc : B≠C := by intro e; rw [e] at rb; omega
  apply sieve_sound ha hab hbc hcd
  simp only [sieve,Bool.or_eq_true,hD]
  rcases first B b₀ hB b₁ with hb | hb
  · rcases first C c₀ hC c₁ with hc | hc
    · exact Or.inl (Or.inl (Or.inl (Or.inr (fourPass_of_scaled hd u (cross B hb C hc bc)))))
    · exact Or.inl (Or.inl (Or.inr (fourPass_of_scaled hd u (by simpa only [hu] using hc))))
  · exact Or.inl (Or.inr (fourPass_of_scaled hd u (by simpa only [hu] using hb)))

end CoverFive.Finite
