import CoverFive.FiniteWindow
import CoverFive.FiniteSmall
import CoverFive.NormalForm
import CoverFive.Density

namespace CoverFive

/-- All integer translates and both orientations are included. The inclusive
support interval has endpoint difference 32 and contains 33 integer sites. -/
theorem window32_maximum : IsGreatest
    {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ (∃ l : ℤ, ∀ s ∈ S, l ≤ s ∧ s ≤ l+32) ∧
      coveringDensity S = δ} (3/11) := by
  refine ⟨⟨s0,s0_card,⟨0,?_⟩,s0_density_eq⟩,?_⟩
  · intro s hs
    simp [s0] at hs
    omega
  rintro δ ⟨S,hS,⟨l,hspan⟩,rfl⟩
  apply density_le_of_periodicBound
  refine periodicBound_on_of_normalized (P:=fun d => d≤32) (fun _ _ h₁ h₂ => h₁.trans h₂) ?_ S hS ?_
  · intro a b c d hd ha hab hbc hcd hg hw
    let R : Finite.Shape := ⟨a,b,c,d⟩
    change PeriodicBound R.points
    by_cases low : d≤24
    · exact Finite.small_all (S:=R) (by change 4≤d; omega) low ha hab hbc hcd
    · apply Finite.window_all (S:=R) (by change 25≤d; omega) hd ha hab hbc hcd hw
      change decide (Nat.gcd (Nat.gcd a b) (Nat.gcd c d)=1) = true
      simpa only [decide_eq_true_eq,Nat.gcd_assoc] using hg
  · intro x hx y hy
    have h₁ := (hspan x hx).1
    have h₂ := (hspan y hy).2
    change (y-x).toNat ≤ 32
    omega

end CoverFive
