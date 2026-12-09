import CoverFive.BJRBridge

namespace CoverFive.BJR

/-- The extremal value in the finite-interval formulation of the original question. -/
theorem maximum_iff_finite : FivePointMaximum ↔
    IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ finiteDensity S = δ} (3/11) := by
  have same : {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ coveringDensity S = δ} =
      {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ finiteDensity S = δ} := by
    ext δ
    constructor
    · rintro ⟨S, hc, he⟩
      have hn : S.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨S, hc, (coveringDensity_eq_finiteDensity hn).symm.trans he⟩
    · rintro ⟨S, hc, he⟩
      have hn : S.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨S, hc, (coveringDensity_eq_finiteDensity hn).trans he⟩
  unfold FivePointMaximum
  rw [same]

#print axioms maximum_iff_finite

end CoverFive.BJR
