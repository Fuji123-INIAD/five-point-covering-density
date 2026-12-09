import CoverFive.GeometryPlanar
import Mathlib.Data.Int.GCD

namespace CoverFive.Geometry

private theorem normalize_minors (U V W : ℤ) (hne : U ≠ 0 ∨ V ≠ 0 ∨ W ≠ 0) :
    ∃ g a b c : ℤ, g ≠ 0 ∧ U = a*g ∧ V = b*g ∧ W = c*g ∧
      (a%2=1 ∨ b%2=1 ∨ c%2=1) := by
  let h : ℤ := Int.gcd U V
  let g : ℤ := Int.gcd h W
  have hhU : h ∣ U := Int.gcd_dvd_left
  have hhV : h ∣ V := Int.gcd_dvd_right
  have hgh : g ∣ h := Int.gcd_dvd_left
  have hgW : g ∣ W := Int.gcd_dvd_right
  obtain ⟨a,ha⟩ := hgh.trans hhU
  obtain ⟨b,hb⟩ := hgh.trans hhV
  obtain ⟨c,hc⟩ := hgW
  have hg : g ≠ 0 := by
    intro hz
    simp [hz] at ha hb hc
    exact hne.elim (fun hu => hu ha) (fun h => h.elim (fun hv => hv hb) (fun hw => hw hc))
  refine ⟨g,a,b,c,hg,ha.trans (mul_comm _ _), hb.trans (mul_comm _ _), hc.trans (mul_comm _ _), ?_⟩
  by_contra! hn
  have aux {u z : ℤ} (he : u = g*z) (ho : z%2 ≠ 1) : 2*g ∣ u := by
    refine ⟨z/2, ?_⟩
    have hz : z = 2*(z/2) := by omega
    linear_combination he + g*hz
  have hh : 2*g ∣ h := Int.dvd_coe_gcd (aux ha hn.1) (aux hb hn.2.1)
  obtain ⟨t,ht⟩ : 2*g ∣ g := Int.dvd_coe_gcd hh (aux hc hn.2.2)
  have h1 : (1:ℤ) = 2*t := by
    apply mul_left_cancel₀ hg
    linear_combination ht
  omega

private theorem from_pair_minors (A : Finset Plane) (p u w v : Plane) (g D E F : ℤ)
    (hp : p ∈ A) (hu : p+u ∈ A) (hw : p+w ∈ A) (hv : p+w+v ∈ A)
    (hg : g ≠ 0) (hn : det u v ≠ 0)
    (hD : det u v = D*g) (hE : det w v = E*g) (hF : det u w = F*g)
    (he : D%2=0) (ho : E%2=1 ∨ F%2=1) : HasPeriodicColors A := by
  have hd2 : D = 2*(D/2) := by omega
  rcases ho with ho|ho
  · have h2 : E = 2*(E/2)+1 := by omega
    apply colorable_of_pair A p u w v (v.2,-v.1) g (D/2) 0 (E/2) hp hu hw hv hn hg
    · dsimp; unfold det at hD; linear_combination hD + g*hd2
    · dsimp; ring
    · dsimp; unfold det at hE; linear_combination hE + g*h2
  · have h2 : F = 2*(F/2)+1 := by omega
    apply colorable_of_pair A p u w v (-u.2,u.1) g 0 (D/2) (F/2) hp hu hw hv hn hg
    · dsimp; ring
    · dsimp; unfold det at hD; linear_combination hD + g*hd2
    · dsimp; unfold det at hF; linear_combination hF + g*h2

/-- Three pairings have to be tested. A common gcd of the three signed
triangle minors supplies the correct lattice normalization automatically. -/
theorem four_nonparallel (A : Finset Plane) (p x y z : Plane)
    (hp : p ∈ A) (hx : p+x ∈ A) (hy : p+y ∈ A) (hz : p+z ∈ A)
    (h₁ : det x (z-y) ≠ 0) (h₂ : det y (z-x) ≠ 0) (h₃ : det z (y-x) ≠ 0) :
    HasPeriodicColors A := by
  have hnon : det x y ≠ 0 ∨ det x z ≠ 0 ∨ det y z ≠ 0 := by
    by_contra! h
    apply h₁
    dsimp [det] at h ⊢
    linear_combination h.2.1 - h.1
  obtain ⟨g,a,b,c,hg,ha,hb,hc,ho⟩ := normalize_minors _ _ _ hnon
  have chooser : ((b-a)%2=0 ∧ (c%2=1 ∨ a%2=1)) ∨
      ((c+a)%2=0 ∧ (b%2=1 ∨ (-a)%2=1)) ∨
      ((b-c)%2=0 ∧ (a%2=1 ∨ (-b)%2=1)) := by
    have bit (u : ℤ) : u%2=0 ∨ u%2=1 := by omega
    rcases bit a with h|h <;> rcases bit b with h'|h' <;> rcases bit c with h''|h'' <;> omega
  rcases chooser with h|h|h
  · apply from_pair_minors A p x y (z-y) g (b-a) c a hp hx hy
      (by convert hz using 1 <;> abel) hg h₁ _ _ ha h.1 h.2
    · dsimp [det] at ha hb ⊢; linear_combination hb-ha
    · dsimp [det] at hc ⊢; linear_combination hc
  · apply from_pair_minors A p y x (z-x) g (c+a) b (-a) hp hy hx
      (by convert hz using 1 <;> abel) hg h₂ _ _ _ h.1 h.2
    · dsimp [det] at hc ha ⊢; linear_combination hc+ha
    · dsimp [det] at hb ⊢; linear_combination hb
    · dsimp [det] at ha ⊢; linear_combination -ha
  · apply from_pair_minors A p z x (y-x) g (b-c) a (-b) hp hz hx
      (by convert hy using 1 <;> abel) hg h₃ _ _ _ h.1 h.2
    · dsimp [det] at hb hc ⊢; linear_combination hb-hc
    · dsimp [det] at ha ⊢; linear_combination ha
    · dsimp [det] at hb ⊢; linear_combination -hb

end CoverFive.Geometry
