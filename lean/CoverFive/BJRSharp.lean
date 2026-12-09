import CoverFive.BJRBridge
import CoverFive.BJRAverage

namespace CoverFive.BJR

/-- Uniform finite-size comparison using only the support width and the limiting density.
The upper estimate averages translates of a periodized finite optimizer for each k,
then takes the infimum over k. -/
theorem tau_sandwich {S : Finset ℤ} (hS : S.Nonempty) {d : ℕ} (l : ℤ)
    (hsupp : ∀ s ∈ S, l ≤ s ∧ s ≤ l+(d:ℤ)) (n : ℕ) :
    (n:ℝ)*coveringDensity S ≤ tau S n ∧
    (tau S n:ℝ) ≤ ((n:ℝ)+d)*coveringDensity S := by
  by_cases hn : n = 0
  · subst n
    have hr : CoversInterval S ∅ 0 := by intro x h₁ h₂; omega
    have hzero : tau S 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using tau_le hr)
    have nn : 0 ≤ coveringDensity S := by
      rw [coveringDensity_eq_finiteDensity hS]
      apply le_csInf (show (Set.range (fun k : {k:ℕ // 0<k} => (tau S k.val:ℝ)/k.val)).Nonempty
        from ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩)
      rintro _ ⟨k,rfl⟩
      positivity
    simp [hzero, mul_nonneg (by positivity : (0:ℝ) ≤ d) nn]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hdR : 0 < (n:ℝ)+d := by positivity
  constructor
  · simpa [mul_comm] using (le_div_iff₀ hnR).mp (density_le_tau hS (by omega : 0<n))
  · have hu : (tau S n:ℝ)/((n:ℝ)+d) ≤ finiteDensity S := by
      apply le_csInf (show (Set.range (fun k : {k:ℕ // 0<k} => (tau S k.val:ℝ)/k.val)).Nonempty
        from ⟨_, ⟨⟨1,by decide⟩,rfl⟩⟩)
      rintro _ ⟨k,rfl⟩
      have hk : (0:ℝ) < k.val := by exact_mod_cast k.property
      obtain ⟨A,hA,hcard⟩ := tau_attained hS k.val
      have hb := tau_periodic_diameter l k.property (folded_subset k.property A)
        (periodize k.property hA) hsupp n
      have hc : (folded k.val A).card ≤ tau S k.val := hcard ▸
        (Finset.card_image_le (s:=A) (f:=fun z => (z%(k.val:ℤ)).toNat))
      have hb' := hb.trans (Nat.mul_le_mul_left (n+d) hc)
      have hr : (k.val:ℝ)*tau S n ≤ ((n:ℝ)+d)*tau S k.val := by exact_mod_cast hb'
      exact (div_le_div_iff₀ hdR hk).mpr (by linarith only [hr])
    rw [← coveringDensity_eq_finiteDensity hS] at hu
    simpa [mul_comm] using (div_le_iff₀ hdR).mp hu

/-- The exact density and width give a one-sided finite error bounded by 24. -/
theorem tau_s0_sharp (n : ℕ) : 3*n ≤ 11*tau s0 n ∧ 11*tau s0 n ≤ 3*n+24 := by
  have h := tau_sandwich (S := s0) (d:=8) ⟨0,by decide⟩ 0
    (fun s hs => by simp [s0] at hs; omega) n
  rw [s0_density_eq] at h
  have h₁ : 3*(n:ℝ) ≤ 11*tau s0 n := by linarith [h.1]
  have h₂ : 11*(tau s0 n:ℝ) ≤ 3*n+24 := by linarith [h.2]
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

end CoverFive.BJR
