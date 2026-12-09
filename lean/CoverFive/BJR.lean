import CoverFive.Lower
import CoverFive.PeriodCount
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Lattice
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! BJR's finite-interval minimum: centers can be placed anywhere in ℤ,
and only positions 1 through n have to be covered. -/

namespace CoverFive.BJR

def CoversInterval (S T : Finset ℤ) (n : ℕ) : Prop :=
  ∀ x : ℤ, 1 ≤ x → x ≤ n → ∃ s ∈ S, x-s ∈ T

private def feasible (S : Finset ℤ) (n : ℕ) : Set ℕ :=
  {k | ∃ T : Finset ℤ, CoversInterval S T n ∧ T.card = k}

/-- The number denoted τ(S,n) in BJR. Its minimum is attained for nonempty S. -/
noncomputable def tau (S : Finset ℤ) (n : ℕ) : ℕ := sInf (feasible S n)

theorem tau_le {S T : Finset ℤ} {n : ℕ} (h : CoversInterval S T n) : tau S n ≤ T.card :=
  Nat.sInf_le (show T.card ∈ feasible S n from ⟨T,h,rfl⟩)

theorem tau_attained {S : Finset ℤ} (hS : S.Nonempty) (n : ℕ) :
    ∃ T, CoversInterval S T n ∧ T.card = tau S n := by
  obtain ⟨s,hs⟩ := hS
  let T : Finset ℤ := Finset.Icc (1-s) ((n:ℤ)-s)
  have hh : CoversInterval S T n := by
    intro x h₁ h₂
    exact ⟨s, hs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  exact Nat.sInf_mem (show (feasible S n).Nonempty from ⟨T.card,T,hh,rfl⟩)

noncomputable def restriction (T : Set ℤ) (a : ℤ) (n : ℕ) : Finset ℤ := by
  classical
  exact ((Finset.range n).filter fun i : ℕ => a+(i:ℤ) ∈ T).image (fun i : ℕ => a+(i:ℤ))

theorem restriction_card (T : Set ℤ) (a : ℤ) (n : ℕ) :
    (restriction T a n).card = intervalCount T a n := by
  classical
  unfold restriction intervalCount
  rw [Finset.card_image_of_injective _ (fun i j h => by omega)]
  simpa using Finset.sum_filter (s := Finset.range n) (fun i => a+(i:ℤ) ∈ T)
    (fun _ => (1:ℕ))

theorem mem_restriction {T : Set ℤ} {a z : ℤ} {n : ℕ} :
    z ∈ restriction T a n ↔ z ∈ T ∧ a ≤ z ∧ z < a+n := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    have hb := Finset.mem_range.mp hi
    exact ⟨ht, by omega, by omega⟩
  · rintro ⟨ht,hl,hu⟩
    let i := (z-a).toNat
    have he : a+(i:ℤ) = z := by dsimp [i]; omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), he.symm ▸ ht⟩, he⟩

/-- Extend a finite witness by taking every point outside the target interval.
Since 0 ∈ S₀ this covers the whole line, without adding an interior center. -/
theorem finite_witness_lower {T : Finset ℤ} {n : ℕ} (h : CoversInterval s0 T n) :
    3*n ≤ 11*T.card + 24 := by
  let U : Set ℤ := {x | x ∈ T ∨ x<1 ∨ (n:ℤ)<x}
  have hU : Covers s0 U := by
    intro x
    by_cases hx : 1 ≤ x ∧ x ≤ n
    · obtain ⟨s,hs,ht⟩ := h x hx.1 hx.2
      exact ⟨s,hs,Or.inl ht⟩
    · use 0, (by decide : (0:ℤ) ∈ s0)
      change x-0 ∈ T ∨ x-0 < 1 ∨ (n:ℤ) < x-0
      omega
  have hsub : restriction U 1 n ⊆ T := by
    intro x hx
    obtain ⟨hmem,hl,hr⟩ := mem_restriction.mp hx
    change x ∈ T ∨ x < 1 ∨ (n:ℤ) < x at hmem
    rcases hmem with ht | ht | ht
    · exact ht
    · omega
    · omega
  have hcount := Finset.card_le_card hsub
  rw [restriction_card] at hcount
  have hl := lower_interval hU 1 n
  omega

theorem tau_s0_lower (n : ℕ) : 3*n ≤ 11*tau s0 n + 24 := by
  obtain ⟨T,hT,ht⟩ := tau_attained (S := s0) ⟨0,by decide⟩ n
  rw [← ht]
  exact finite_witness_lower hT

/-- Restrict a whole-line covering to a padded interval, which keeps every
possible center needed to cover [1,n]. -/
theorem tau_le_padded {S : Finset ℤ} {T : Set ℤ} (h : Covers S T) {R : ℕ}
    (hr : ∀ s ∈ S, -(R:ℤ) ≤ s ∧ s ≤ R) (n : ℕ) :
    tau S n ≤ intervalCount T (1-(R:ℤ)) (n+2*R) := by
  rw [← restriction_card]
  apply tau_le
  intro x hxl hxu
  obtain ⟨s,hs,ht⟩ := h x
  obtain ⟨hl,hu⟩ := hr s hs
  refine ⟨s,hs,mem_restriction.mpr ⟨ht, by omega, ?_⟩⟩
  push_cast
  omega

/-- Explicit finite BJR upper estimate for any periodic witness, including
shapes which have both negative and positive offsets. -/
theorem tau_periodic_upper_radius {S : Finset ℤ} {q R : ℕ} {C : Finset ℕ}
    (hq : 0<q) (hC : C ⊆ Finset.range q) (h : Covers S (periodSet q C))
    (hr : ∀ s ∈ S, -(R:ℤ) ≤ s ∧ s ≤ R) (n : ℕ) :
    q * tau S n ≤ n*C.card + (2*R+q)*C.card := by
  have ht := Nat.mul_le_mul_left q (tau_le_padded h hr n)
  have he := (abs_le.mp (period_discrepancy hq hC (1-(R:ℤ)) (n+2*R))).2
  have hz : (q:ℤ) * tau S n ≤ (q:ℤ) * intervalCount (periodSet q C) (1-(R:ℤ)) (n+2*R) := by
    exact_mod_cast ht
  have goalZ : (q:ℤ)*tau S n ≤ (n:ℤ)*C.card + (2*(R:ℤ)+q)*C.card := by
    push_cast at he
    nlinarith
  exact_mod_cast goalZ

theorem tau_periodic_upper {S : Finset ℤ} {q : ℕ} {C : Finset ℕ}
    (hq : 0<q) (hC : C ⊆ Finset.range q) (h : Covers S (periodSet q C)) :
    ∃ K : ℕ, ∀ n, q*tau S n ≤ n*C.card + K := by
  let R : ℕ := S.sup Int.natAbs
  refine ⟨(2*R+q)*C.card, fun n => tau_periodic_upper_radius hq hC h ?_ n⟩
  intro s hs
  have hR : s.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hs
  have hp : s ≤ (s.natAbs:ℤ) := Int.le_natAbs
  have hm : -s ≤ (s.natAbs:ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -s))
  omega

theorem tau_s0_upper (n : ℕ) : 11*tau s0 n ≤ 3*n + 81 := by
  have h := tau_periodic_upper_radius (q:=11) (C:=centers11) (R:=8) (by decide)
    (by decide) s0_periodic (fun s hs => by simp [s0] at hs; omega) n
  have hc : centers11.card = 3 := by decide
  rw [hc] at h
  omega

/-- BJR's limiting finite-interval minimum for the extremal shape. -/
theorem tau_s0_tendsto :
    Filter.Tendsto (fun n : ℕ => (tau s0 n : ℝ) / n) Filter.atTop (nhds ((3:ℝ)/11)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (81/(11*ε))
  refine ⟨N+1, fun n hn => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hsmall := (div_lt_iff₀ (by positivity : 0 < 11*ε)).mp hN
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
  have ht := mul_le_mul_of_nonneg_right hNn (show 0 ≤ 11*ε by positivity)
  have lo : 3*(n:ℝ) ≤ 11*tau s0 n+24 := by exact_mod_cast tau_s0_lower n
  have hi : 11*(tau s0 n:ℝ) ≤ 3*n+81 := by exact_mod_cast tau_s0_upper n
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hlt : ((3:ℝ)/11-ε) * n < tau s0 n := by nlinarith
    have hdiv := (lt_div_iff₀ hn').mpr hlt
    linarith
  · have hlt : (tau s0 n : ℝ) < ((3:ℝ)/11+ε)*n := by nlinarith
    have hdiv := (div_lt_iff₀ hn').mpr hlt
    linarith

end CoverFive.BJR
