import CoverFive.BJRSharp

namespace CoverFive.BJR

/-- Concatenate finite covers. The center sets may overlap across the join. -/
theorem tau_subadditive {S : Finset ℤ} (hS : S.Nonempty) (n m : ℕ) :
    tau S (n+m) ≤ tau S n + tau S m := by
  obtain ⟨A,hA,ha⟩ := tau_attained hS n
  obtain ⟨B,hB,hb⟩ := tau_attained hS m
  let C := B.image (fun z => z+(n:ℤ))
  have hc : CoversInterval S (A∪C) (n+m) := by
    intro x h₁ h₂
    by_cases hx : x≤n
    · obtain ⟨s,hs,ht⟩ := hA x h₁ hx
      exact ⟨s,hs,Finset.mem_union_left _ ht⟩
    · obtain ⟨s,hs,ht⟩ := hB (x-n) (by omega) (by omega)
      exact ⟨s,hs,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ht,by ring⟩)⟩
  calc
    _ ≤ (A∪C).card := tau_le hc
    _ ≤ A.card+C.card := Finset.card_union_le _ _
    _ ≤ _ := by rw [← ha,← hb]; exact Nat.add_le_add_left Finset.card_image_le _

theorem tau_mono {S : Finset ℤ} (hS : S.Nonempty) {n m : ℕ} (hn : n≤m) : tau S n ≤ tau S m := by
  obtain ⟨A,hA,he⟩ := tau_attained hS m
  rw [← he]
  exact tau_le (fun x h₁ h₂ => hA x h₁ (by omega))

private theorem witness {A : Finset ℤ} {n : ℕ}
    (h : ∀ i : Fin n, ∃ s ∈ s0, ((i.val:ℤ)+1)-s ∈ A) : tau s0 n ≤ A.card := by
  apply tau_le
  intro x hx hn
  let i : Fin n := ⟨(x-1).toNat, by omega⟩
  have he : (i.val:ℤ)+1 = x := by dsimp [i]; omega
  simpa only [he] using h i

private theorem small_windows : tau s0 2 ≤ 1 ∧ tau s0 7 ≤ 2 ∧
    tau s0 11 ≤ 3 ∧ tau s0 14 ≤ 4 := by
  exact ⟨witness (A:={1}) (by decide), witness (A:={1,3}) (by decide),
    witness (A:={1,2,7}) (by decide), witness (A:={1,2,4,10}) (by decide)⟩

private theorem three_lower : 2 ≤ tau s0 3 := by
  obtain ⟨A,hA,he⟩ := tau_attained (S:=s0) ⟨0,by decide⟩ 3
  by_contra hbad
  have one : A.card ≤ 1 := by omega
  obtain ⟨s,hs,ht⟩ := hA 1 (by decide) (by decide)
  obtain ⟨v,hv,hw⟩ := hA 2 (by decide) (by decide)
  obtain ⟨u,hu,hz⟩ := hA 3 (by decide) (by decide)
  have e₁ := Finset.card_le_one.mp one _ ht _ hw
  have e₂ := Finset.card_le_one.mp one _ ht _ hz
  simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hs hv hu
  omega

/-- Exact finite-interval minimum for every length. Away from the single
exception n=3 this is the ceiling of the limiting lower bound 3n/11. -/
theorem tau_s0_exact (n : ℕ) : tau s0 n = if n=3 then 2 else (3*n+10)/11 := by
  have hS : s0.Nonempty := ⟨0,by decide⟩
  obtain ⟨h₂,h₇,h₁₁,h₁₄⟩ := small_windows
  have h₀ : tau s0 0 = 0 := by
    have h : CoversInterval s0 ∅ 0 := by intro x hl hu; omega
    simpa using tau_le h
  have min (m : ℕ) : (3*m+10)/11 ≤ tau s0 m := by have := (tau_s0_sharp m).1; omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n=3
    · subst n
      change tau s0 3 = 2
      exact Nat.le_antisymm ((tau_mono hS (by decide : 3≤7)).trans h₇) three_lower
    rw [if_neg h3]
    refine Nat.le_antisymm ?_ (min n)
    by_cases hn : n≤11
    · by_cases hz : n=0
      · subst n; simp [h₀]
      by_cases ha : n≤2
      · have := (tau_mono hS ha).trans h₂; omega
      by_cases hb : n≤7
      · have := (tau_mono hS hb).trans h₇; omega
      have := (tau_mono hS hn).trans h₁₁
      omega
    by_cases h14 : n=14
    · subst n; exact h₁₄
    have hh := ih (n-11) (by omega)
    rw [if_neg (by omega : n-11 ≠ 3)] at hh
    have ha := tau_subadditive hS (n-11) 11
    rw [show n-11+11=n by omega, hh] at ha
    omega

end CoverFive.BJR
