import CoverFive.BJRSharp
import CoverFive.LowerDensity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace CoverFive.BJR

open Filter

/-- The centers in any window of length n+d cover an interior translate of
[1,n] if the support of S lies within an interval of width d. -/
theorem window_minimum {S : Finset ℤ} {T : Set ℤ} (cover : Covers S T) {l : ℤ} {d : ℕ}
    (support : ∀ s ∈ S, l≤s ∧ s≤l+(d:ℤ)) (a : ℤ) (n : ℕ) :
    tau S n ≤ intervalCount T a (n+d) := by
  let k : ℤ := a+l+d-1
  let B := restriction T a (n+d)
  let A := B.image (fun z => z-k)
  have hh : CoversInterval S A n := by
    intro x h₁ h₂
    obtain ⟨s,hs,ht⟩ := cover (x+k)
    have bounds := support s hs
    refine ⟨s,hs,Finset.mem_image.mpr ⟨x+k-s,mem_restriction.mpr ⟨ht,?_,?_⟩,by ring⟩⟩ <;>
      dsimp [k] <;> omega
  have card : A.card ≤ intervalCount T a (n+d) := by
    rw [← restriction_card]
    exact Finset.card_image_le
  exact (tau_le hh).trans card

/-- Lower frequencies uniformly in the origin, for a completely arbitrary
finite nonempty signed shape and arbitrary (even aperiodic) center set. -/
theorem uniform_lower {S : Finset ℤ} (hS : S.Nonempty) {T : Set ℤ} (cov : Covers S T)
    {r : ℝ} (hr : r < coveringDensity S) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℤ, r ≤ (intervalCount T a n:ℝ)/n := by
  let l := S.min' hS
  let d := (S.max' hS-l).toNat
  have bounds (s : ℤ) (hs : s∈S) : l≤s ∧ s≤l+(d:ℤ) := by
    have h₁ := S.min'_le s hs
    have h₂ := S.le_max' s hs
    dsimp only [l,d] at *
    omega
  obtain ⟨K,hK⟩ := exists_nat_gt ((d:ℝ)*coveringDensity S/(coveringDensity S-r))
  refine ⟨K+d+1,fun n hn a => ?_⟩
  have hd : d≤n := by omega
  have hK' : (K:ℝ)≤n := by exact_mod_cast (show K≤n by omega)
  have gap : 0 < coveringDensity S-r := by linarith
  have hchange := (div_lt_iff₀ gap).mp hK
  have hmul := mul_le_mul_of_nonneg_right hK' gap.le
  have hw := window_minimum cov bounds a (n-d)
  rw [Nat.sub_add_cancel hd] at hw
  have hcount : ((n:ℝ)-d)*coveringDensity S ≤ intervalCount T a n := by
    have h := (tau_sandwich hS l bounds (n-d)).1
    rw [Nat.cast_sub hd] at h
    exact h.trans (by exact_mod_cast hw)
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ hnR).mpr
  nlinarith only [hchange,hmul,hcount]

/-- The lower limit along any drifting sequence of growing intervals also
gives a lower bound for every covering center set. -/
theorem density_le_cover_liminf {S : Finset ℤ} (hS : S.Nonempty) {T : Set ℤ}
    (cov : Covers S T) (a : ℕ → ℤ) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    coveringDensity S ≤ liminf (fun i => (intervalCount T (a i) (n i) : ℝ) / n i) atTop := by
  let f := fun i => (intervalCount T (a i) (n i) : ℝ) / n i
  have ub (i : ℕ) : f i ≤ 1 := by
    dsimp [f]
    by_cases hz : n i=0
    · simp [hz]
    · have hi : (0:ℝ)<n i := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ hi).mpr
      simpa only [one_mul] using (show (intervalCount T (a i) (n i):ℝ) ≤ n i by
        exact_mod_cast intervalCount_le T (a i) (n i))
  have lb (i : ℕ) : 0 ≤ f i := by dsimp [f]; positivity
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop ub)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall lb))).mpr
  intro r hr
  obtain ⟨N,hN⟩ := uniform_lower hS cov hr
  exact (tendsto_atTop.mp hn N).mono fun i hi => hN (n i) hi (a i)

/-- All covers are included, whether or not their frequencies converge. -/
noncomputable def lowerValues (S : Finset ℤ) (a : ℕ → ℤ) (n : ℕ → ℕ) : Set ℝ :=
  {r | ∃ T : Set ℤ, Covers S T ∧ liminf (fun i => (intervalCount T (a i) (n i) : ℝ)/n i) atTop = r}

/-- Even allowing oscillating covers and taking their lower limits gives the
BJR optimum. Origins are arbitrary; the lengths dominate their index. -/
theorem coveringDensity_eq_inf_liminf {S : Finset ℤ} (hS : S.Nonempty) (a : ℕ → ℤ)
    (n : ℕ → ℕ) (hn : ∀ i, i≤n i) : coveringDensity S = sInf (lowerValues S a n) := by
  have tend : Tendsto n atTop atTop := tendsto_atTop.mpr fun k =>
    eventually_atTop.mpr ⟨k,fun i hi => hi.trans (hn i)⟩
  have period {q : ℕ} (hq : 0<q) {A : Finset ℤ} (hA : CoversInterval S A q) :
      ((folded q A).card : ℝ)/q ∈ lowerValues S a n :=
    ⟨_,periodize hq hA,(periodic_frequency hq (folded_subset hq A) a n hn).liminf_eq⟩
  obtain ⟨A,hA,_⟩ := tau_attained hS 1
  have nonempty : (lowerValues S a n).Nonempty := ⟨_,period (by decide : 0<1) hA⟩
  have lower (r : ℝ) (hr : r ∈ lowerValues S a n) : coveringDensity S ≤ r := by
    obtain ⟨T,cov,rfl⟩ := hr
    exact density_le_cover_liminf hS cov a n tend
  apply le_antisymm (le_csInf nonempty lower)
  rw [coveringDensity_eq_finiteDensity hS]
  change sInf (lowerValues S a n) ≤ sInf (Set.range (fun k : {k:ℕ // 0<k} => (tau S k.val:ℝ)/k.val))
  apply le_csInf (show (Set.range (fun k : {k:ℕ // 0<k} => (tau S k.val:ℝ)/k.val)).Nonempty from
    ⟨_,⟨⟨1,by decide⟩,rfl⟩⟩)
  rintro _ ⟨k,rfl⟩
  obtain ⟨B,hB,hsz⟩ := tau_attained hS k.val
  apply le_trans (csInf_le (show BddBelow (lowerValues S a n) from ⟨coveringDensity S,lower⟩) (period k.property hB))
  have hcard : (folded k.val B).card ≤ tau S k.val := hsz ▸
    (Finset.card_image_le (s:=B) (f:=fun z => (z%(k.val:ℤ)).toNat))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end CoverFive.BJR
