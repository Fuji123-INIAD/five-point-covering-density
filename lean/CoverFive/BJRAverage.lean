import CoverFive.BJR

namespace CoverFive.BJR

/-- Average exactly over all translations of a periodic window. -/
theorem sum_windows {q : ℕ} (hq : 0<q) {C : Finset ℕ} (hC : C ⊆ Finset.range q) (n : ℕ) :
    (∑ a ∈ Finset.range q, intervalCount (periodSet q C) (a:ℤ) n) = n*C.card := by
  classical
  let T := periodSet q C
  calc
    _ = ∑ i ∈ Finset.range n, ∑ a ∈ Finset.range q,
        if (a:ℤ)+(i:ℤ) ∈ T then (1:ℕ) else 0 := by
      unfold intervalCount
      exact Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, intervalCount T (i:ℤ) q := by
      apply Finset.sum_congr rfl
      intro i _
      unfold intervalCount
      apply Finset.sum_congr rfl
      intro a _
      rw [add_comm (a:ℤ) (i:ℤ)]
    _ = _ := by simp [T, count_period hq hC]

theorem exists_cheap_window {q : ℕ} (hq : 0<q) {C : Finset ℕ} (hC : C ⊆ Finset.range q)
    (n : ℕ) : ∃ a < q, q*intervalCount (periodSet q C) (a:ℤ) n ≤ n*C.card := by
  classical
  by_cases hex : ∃ a < q, q*intervalCount (periodSet q C) (a:ℤ) n ≤ n*C.card
  · exact hex
  exfalso
  have strict (a : ℕ) (ha : a ∈ Finset.range q) :
      n*C.card < q*intervalCount (periodSet q C) (a:ℤ) n :=
    lt_of_not_ge (fun h => hex ⟨a, Finset.mem_range.mp ha, h⟩)
  have hs := Finset.sum_lt_sum (fun a ha => (strict a ha).le)
    ⟨0, Finset.mem_range.mpr hq, strict 0 (Finset.mem_range.mpr hq)⟩
  have hleft : (∑ _i ∈ Finset.range q, n*C.card) = q*(n*C.card) := by simp
  have hright : (∑ i ∈ Finset.range q, q*intervalCount (periodSet q C) (i:ℤ) n) =
      q*(n*C.card) := by rw [← Finset.mul_sum, sum_windows hq hC]
  rw [hleft, hright] at hs
  exact (lt_irrefl _ hs)

/-- The best translation of the centers pays only the support diameter d in the
finite upper estimate. The support interval [l,l+d] may begin at any integer. -/
theorem tau_periodic_diameter {S : Finset ℤ} {q d : ℕ} {C : Finset ℕ} (l : ℤ)
    (hq : 0<q) (hC : C ⊆ Finset.range q) (hcov : Covers S (periodSet q C))
    (hsupp : ∀ s ∈ S, l ≤ s ∧ s ≤ l+(d:ℤ)) (n : ℕ) :
    q*tau S n ≤ (n+d)*C.card := by
  obtain ⟨u, _, hu⟩ := exists_cheap_window hq hC (n+d)
  let k : ℤ := u+l+d-1
  let B := restriction (periodSet q C) (u:ℤ) (n+d)
  let A := B.image (fun w => w-k)
  have hA : CoversInterval S A n := by
    intro x hx hn
    obtain ⟨s,hs,ht⟩ := hcov (x+k)
    have hz := hsupp s hs
    refine ⟨s, hs, Finset.mem_image.mpr ⟨x+k-s, ?_, by ring⟩⟩
    apply mem_restriction.mpr
    refine ⟨ht, ?_, ?_⟩ <;> dsimp [k] <;> omega
  have hcard : A.card ≤ intervalCount (periodSet q C) (u:ℤ) (n+d) := by
    rw [← restriction_card]
    exact Finset.card_image_le
  exact (Nat.mul_le_mul_left q ((tau_le hA).trans hcard)).trans hu

/-- The two finite BJR estimates differ from 3n by at most 24 on either side. -/
theorem tau_s0_discrepancy (n : ℕ) :
    |11*(tau s0 n:ℤ) - 3*(n:ℤ)| ≤ 24 := by
  have hu := tau_periodic_diameter (S:=s0) (q:=11) (C:=centers11) (d:=8) 0 (by decide)
    (by decide) s0_periodic (fun s hs => by simp [s0] at hs; omega) n
  have hc : centers11.card = 3 := by decide
  rw [hc] at hu
  have hl := tau_s0_lower n
  rw [abs_le]
  omega

end CoverFive.BJR
