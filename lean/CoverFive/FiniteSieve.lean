import CoverFive.Finite
import CoverFive.GeometryFour
import CoverFive.Strip
import CoverFive.Normalize

namespace CoverFive.Finite
open Geometry

/-- All pairings of the four lifted points are independent. One residual
may be zero: strict positivity in the other term is sufficient. -/
theorem slope_determinants {x y h t X Y r s : ℤ} (hx : 0 < x) (hxy : x < y)
    (hy : y < h) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≠ s)
    (ex : r+h*X=t*x) (ey : s+h*Y=t*y) :
    det (x,X) ((h,t)-(y,Y)) ≠ 0 ∧ det (y,Y) ((h,t)-(x,X)) ≠ 0 ∧
      det (h,t) ((y,Y)-(x,X)) ≠ 0 := by
  have pos (u v : ℤ) (hu : 0<u) (hv : 0<v) : 0<u*s+v*r := by
    by_cases hz : r=0
    · have hsp : 0<s := by omega
      simpa [hz] using mul_pos hu hsp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le hs) (mul_pos hv (by omega))
  have e₁ : h * det (x,X) ((h,t)-(y,Y)) = x*s+(h-y)*r := by
    dsimp [det]
    linear_combination -(h-y)*ex-x*ey
  have e₂ : h * det (y,Y) ((h,t)-(x,X)) = y*r+(h-x)*s := by
    dsimp [det]
    linear_combination -y*ex-(h-x)*ey
  have e₃ : det (h,t) ((y,Y)-(x,X)) = r-s := by
    dsimp [det]
    linear_combination ey-ex
  refine ⟨?_,?_,?_⟩
  · intro he; rw [he, mul_zero] at e₁; have := pos x (h-y) hx (by omega); omega
  · intro he; rw [he, mul_zero] at e₂
    have := pos (h-x) y (by omega) (by omega)
    linarith
  · rw [e₃]; omega

def fourPoints (x y h : ℕ) : Finset ℤ := {0,(x:ℤ),(y:ℤ),(h:ℤ)}

/-- The actual analytic discharge performed by the four-point sieve. The
finite computation only proposes t; floors, strip and periodic centers are
justified independently, including when one of the two residues vanishes. -/
theorem fourPass_bound {x y h : ℕ} (hx : 0<x) (hxy : x<y) (hy : y<h)
    (ok : fourPass h x y = true) : PeriodicBound (fourPoints x y h) := by
  obtain ⟨t,_,hrs,hw⟩ := fourPass_iff.mp ok
  let r : ℤ := ((t*x)%h : ℕ)
  let s : ℤ := ((t*y)%h : ℕ)
  let X : ℤ := ((t*x)/h : ℕ)
  let Y : ℤ := ((t*y)/h : ℕ)
  have ex : r+(h:ℤ)*X=(t:ℤ)*x := by
    dsimp only [r,X]
    exact_mod_cast Nat.mod_add_div (t*x) h
  have ey : s+(h:ℤ)*Y=(t:ℤ)*y := by
    dsimp only [s,Y]
    exact_mod_cast Nat.mod_add_div (t*y) h
  have hrr : 0≤r := by exact Int.natCast_nonneg _
  have hss : 0≤s := by exact Int.natCast_nonneg _
  have hrne : r≠s := by dsimp only [r,s]; exact_mod_cast hrs
  have hxz : 0 < (x:ℤ) := by exact_mod_cast hx
  have hxyz : (x:ℤ)<y := by exact_mod_cast hxy
  have hyz : (y:ℤ)<h := by exact_mod_cast hy
  obtain ⟨d₁,d₂,d₃⟩ := slope_determinants hxz hxyz hyz hrr hss hrne ex ey
  let A : Finset Plane := {0,((x:ℤ),X),((y:ℤ),Y),((h:ℤ),(t:ℤ))}
  obtain ⟨Q,hQ,color,hper,hcol⟩ := four_nonparallel A 0 ((x:ℤ),X) ((y:ℤ),Y) ((h:ℤ),(t:ℤ))
    (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A]) d₁ d₂ d₃
  have wid : 11*max r s ≤ (h:ℤ) := by dsimp only [r,s]; exact_mod_cast hw
  have hband (p : Plane) (hp : p∈A) :
      -(max r s) ≤ (h:ℤ)*p.2-(t:ℤ)*p.1 ∧ (h:ℤ)*p.2-(t:ℤ)*p.1 ≤ 0 := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
    have hR := le_max_left r s
    have hS := le_max_right r s
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp <;> constructor <;> nlinarith
  have hb := Strip.project (A := A) (d := h) (Q := Q) (t := (t:ℤ)) (m := -(max r s))
    (M := 0) (by omega) hQ (by have := le_max_left r s; omega) (by omega) hband color hcol hper
  simpa [A,fourPoints] using hb

theorem bound_of_subset {A S : Finset ℤ} (ha : PeriodicBound A) (hsub : A ⊆ S) :
    PeriodicBound S := by
  obtain ⟨q,hq,C,hC,hw,hA⟩ := ha
  refine ⟨q,hq,C,hC,hw,?_⟩
  intro x
  obtain ⟨a,haa,hx⟩ := hA x
  exact ⟨a,hsub haa,hx⟩

/-- Any of the five possible deletions supplies a bound for the original five points. -/
theorem sieve_sound {S : Shape} (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c)
    (hcd : S.c<S.d) (ok : sieve S = true) : PeriodicBound S.points := by
  simp only [sieve,Bool.or_eq_true] at ok
  rcases ok with (((h0 | h1) | h2) | h3) | h4
  · have h := periodicBound_translate (fourPass_bound (by omega) (by omega) (by omega) h0) (S.a:ℤ)
    apply bound_of_subset h
    intro z hz
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hz
    rw [← he]
    simp only [fourPoints,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with h0 | h1 | h2 | h3 <;> simp_all [Shape.points] <;> omega
  · apply bound_of_subset (fourPass_bound (by omega) (by omega) (by omega) h1)
    intro z hz
    simp only [fourPoints,Shape.points,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    tauto
  · apply bound_of_subset (fourPass_bound (by omega) (by omega) (by omega) h2)
    intro z hz
    simp only [fourPoints,Shape.points,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    tauto
  · apply bound_of_subset (fourPass_bound (by omega) (by omega) (by omega) h3)
    intro z hz
    simp only [fourPoints,Shape.points,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    tauto
  · apply bound_of_subset (fourPass_bound (by omega) (by omega) (by omega) h4)
    intro z hz
    simp only [fourPoints,Shape.points,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    tauto

end CoverFive.Finite
