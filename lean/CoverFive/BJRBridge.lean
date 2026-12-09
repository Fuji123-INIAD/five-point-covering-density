import CoverFive.BJR
import CoverFive.Density

/-! Equality between whole-line symmetric-density infimum and BJR finite-window
frequencies for every nonempty finite integer shape. -/

namespace CoverFive.BJR

/-- Fold every center of a finite witness modulo the size of its target interval. -/
def folded (q : ℕ) (A : Finset ℤ) : Finset ℕ := A.image (fun z => (z % (q:ℤ)).toNat)

theorem folded_subset {q : ℕ} (hq : 0<q) (A : Finset ℤ) : folded q A ⊆ Finset.range q := by
  intro r hr
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hr
  have hqZ : (0:ℤ) < q := by exact_mod_cast hq
  have h₁ := Int.emod_nonneg z (ne_of_gt hqZ)
  have h₂ := Int.emod_lt_of_pos z hqZ
  apply Finset.mem_range.mpr
  omega

theorem periodize {q : ℕ} (hq : 0<q) {S A : Finset ℤ} (h : CoversInterval S A q) :
    Covers S (periodSet q (folded q A)) := by
  intro x
  have hqZ : (0:ℤ) < q := by exact_mod_cast hq
  let y := 1+(x-1) % (q:ℤ)
  have hr := Int.emod_nonneg (x-1) (ne_of_gt hqZ)
  have hl := Int.emod_lt_of_pos (x-1) hqZ
  obtain ⟨s,hs,ht⟩ := h y (by dsimp [y]; omega) (by dsimp [y]; omega)
  refine ⟨s,hs,?_⟩
  have hy : y ≡ x [ZMOD (q:ℤ)] := by
    have e := (Int.mod_modEq (x-1) (q:ℤ)).add_left 1
    simpa only [show 1+(x-1)=x by ring] using e
  have he := hy.sub_right s
  change (((x-s) % (q:ℤ)).toNat) ∈ folded q A
  exact Finset.mem_image.mpr ⟨y-s,ht,congrArg Int.toNat he⟩

/-- The infimum of all positive finite-window ratios. -/
noncomputable def finiteDensity (S : Finset ℤ) : ℝ :=
  ⨅ n : {n : ℕ // 0<n}, (tau S n.val : ℝ) / n.val

private def ratios (S : Finset ℤ) : Set ℝ :=
  Set.range (fun n : {n : ℕ // 0<n} => (tau S n.val : ℝ) / n.val)

private theorem ratios_nonempty (S : Finset ℤ) : (ratios S).Nonempty :=
  ⟨_, ⟨⟨1,by decide⟩,rfl⟩⟩

private theorem ratios_bdd (S : Finset ℤ) : BddBelow (ratios S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  positivity

theorem finiteDensity_le (S : Finset ℤ) {n : ℕ} (hn : 0<n) :
    finiteDensity S ≤ (tau S n:ℝ) / n :=
  csInf_le (ratios_bdd S) (show (tau S n:ℝ) / n ∈ ratios S from ⟨⟨n,hn⟩,rfl⟩)

private theorem folded_value {q : ℕ} (hq : 0<q) {S A : Finset ℤ} (h : CoversInterval S A q) :
    ((folded q A).card : ℝ)/q ∈ densityValues S := by
  refine ⟨by positivity, _, periodize hq h, ?_⟩
  exact periodic_frequency hq (folded_subset hq A) _ _ (fun n => by omega)

theorem density_le_tau {S : Finset ℤ} (hS : S.Nonempty) {n : ℕ} (hn : 0<n) :
    coveringDensity S ≤ (tau S n:ℝ)/n := by
  obtain ⟨A,hA,he⟩ := tau_attained hS n
  have h₁ := csInf_le (show BddBelow (densityValues S) from ⟨0, fun _ h => h.1⟩) (folded_value hn hA)
  have h₂ : (folded n A).card ≤ tau S n := he ▸ (Finset.card_image_le (s:=A) (f:=fun z => (z%(n:ℤ)).toNat))
  exact h₁.trans (div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity))

/-- Translate [1,2m+1] to [−m,m] before restricting centers. -/
private theorem tau_le_symmetric_count {S : Finset ℤ} {T : Set ℤ} (hcov : Covers S T) {R : ℕ}
    (hr : ∀ s ∈ S, -(R:ℤ) ≤ s ∧ s ≤ R) (m : ℕ) :
    tau S (2*m+1) ≤ intervalCount T (-(m+R:ℕ):ℤ) (2*(m+R)+1) := by
  let B := restriction T (-(m+R:ℕ):ℤ) (2*(m+R)+1)
  let A := B.image (fun z => z+(m:ℤ)+1)
  have h : CoversInterval S A (2*m+1) := by
    intro x hx hn
    obtain ⟨s,hs,ht⟩ := hcov (x-(m:ℤ)-1)
    have ha := hr s hs
    refine ⟨s,hs,Finset.mem_image.mpr ⟨x-(m:ℤ)-1-s, ?_, by ring⟩⟩
    apply mem_restriction.mpr
    refine ⟨ht, ?_, ?_⟩ <;> push_cast at hn ⊢ <;> omega
  have hcard : A.card ≤ intervalCount T (-(m+R:ℕ):ℤ) (2*(m+R)+1) := by
    rw [← restriction_card]
    exact Finset.card_image_le
  exact (tau_le h).trans hcard

theorem finiteDensity_le_densityValue {S : Finset ℤ} {δ : ℝ} (h : δ ∈ densityValues S) :
    finiteDensity S ≤ δ := by
  obtain ⟨hδ0,T,hcov,hδ⟩ := h
  let R := S.sup Int.natAbs
  have hr (s : ℤ) (hs : s∈S) : -(R:ℤ) ≤ s ∧ s ≤ R := by
    have hb : s.natAbs ≤ R := Finset.le_sup (f:=Int.natAbs) hs
    have hp : s ≤ (s.natAbs:ℤ) := Int.le_natAbs
    have hm : -s ≤ (s.natAbs:ℤ) := by simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -s))
    omega
  by_contra hbad
  have hdiff : δ < finiteDensity S := lt_of_not_ge hbad
  let ε := (finiteDensity S - δ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hδ ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt ((δ+ε)*(2*(R:ℝ))/ε)
  let m := k+M+1
  have hm : (M:ℝ) ≤ (2*(m:ℝ)+1) := by exact_mod_cast (show M≤2*m+1 by dsimp [m]; omega)
  have hgap1 := (div_lt_iff₀ hε).mp hM
  have hgap2 := mul_le_mul_of_nonneg_right hm hε.le
  have ksmall : k ≤ m+R := by dsimp [m]; omega
  have hmetric := hk (m+R) ksmall
  change dist ((intervalCount T (-(m+R:ℕ):ℤ) (2*(m+R)+1):ℝ) / (2*(m+R)+1:ℕ)) δ < ε at hmetric
  rw [Real.dist_eq, abs_lt] at hmetric
  have hpos : (0:ℝ) < (2*(m+R)+1:ℕ) := by positivity
  have hpos' : (0:ℝ) < (2*m+1:ℕ) := by positivity
  have hu := (div_lt_iff₀ hpos).mp (show (intervalCount T (-(m+R:ℕ):ℤ) (2*(m+R)+1):ℝ) /
      (2*(m+R)+1:ℕ) < δ+ε by linarith [hmetric.2])
  have hlo := (le_div_iff₀ hpos').mp (finiteDensity_le S (n:=2*m+1) (by omega))
  have hc : (tau S (2*m+1):ℝ) ≤ intervalCount T (-(m+R:ℕ):ℤ) (2*(m+R)+1) := by
    exact_mod_cast tau_le_symmetric_count hcov hr m
  have e : finiteDensity S = (δ+ε)+ε := by dsimp [ε]; ring
  rw [e] at hlo
  push_cast at hu hlo hc
  linarith only [hu, hlo, hc, hgap1, hgap2]

/-- The BJR interval infimum equals the symmetric-density formulation, without
assuming their periodic optimality result. -/
theorem coveringDensity_eq_finiteDensity {S : Finset ℤ} (hS : S.Nonempty) :
    coveringDensity S = finiteDensity S := by
  apply le_antisymm
  · apply le_csInf (ratios_nonempty S)
    rintro _ ⟨n,rfl⟩
    exact density_le_tau hS n.property
  · obtain ⟨A,hA,_⟩ := tau_attained hS 1
    apply le_csInf ⟨_, folded_value (by decide : 0<1) hA⟩
    exact fun _ h => finiteDensity_le_densityValue h

/-- Repeating a near-minimal finite witness gives the limit for the entire
sequence of finite-window minima; this does not require existence of an
optimal periodic code for S. -/
theorem tau_tendsto_coveringDensity {S : Finset ℤ} (hS : S.Nonempty) :
    Filter.Tendsto (fun n : ℕ => (tau S n:ℝ)/n) Filter.atTop (nhds (coveringDensity S)) := by
  rw [coveringDensity_eq_finiteDensity hS]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hp : 0 < ε/2 := by linarith
  have close : ∃ m : {m : ℕ // 0<m}, (tau S m.val:ℝ)/m.val < finiteDensity S + ε/2 := by
    by_contra hno
    have lower : finiteDensity S + ε/2 ≤ finiteDensity S := by
      apply le_csInf (ratios_nonempty S)
      rintro _ ⟨m,rfl⟩
      exact le_of_not_gt (fun h => hno ⟨m,h⟩)
    linarith
  obtain ⟨m,hm⟩ := close
  have hmR : (0:ℝ) < m.val := by exact_mod_cast m.property
  obtain ⟨A,hA,hsz⟩ := tau_attained hS m.val
  obtain ⟨K,hK⟩ := tau_periodic_upper m.property (folded_subset m.property A) (periodize m.property hA)
  have hcard : (folded m.val A).card ≤ tau S m.val := hsz ▸
    (Finset.card_image_le (s:=A) (f:=fun z => (z%(m.val:ℤ)).toNat))
  have hpos := mul_pos hmR hp
  obtain ⟨N,hN⟩ := exists_nat_gt ((K:ℝ)/(m.val*(ε/2)))
  refine ⟨N+1, fun n hn => ?_⟩
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hNN : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
  have ha := (div_lt_iff₀ hpos).mp hN
  have hb := mul_le_mul_of_nonneg_right hNN hpos.le
  have hbound : m.val*tau S n ≤ n*tau S m.val + K :=
    (hK n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _)
  have hboundR : (m.val:ℝ)*tau S n ≤ (n:ℝ)*tau S m.val + K := by exact_mod_cast hbound
  have hclose := mul_lt_mul_of_pos_left ((div_lt_iff₀ hmR).mp hm) hnR
  have upper : (tau S n:ℝ)/n < finiteDensity S + ε := by
    apply (div_lt_iff₀ hnR).mpr
    apply (mul_lt_mul_left hmR).mp
    nlinarith
  have lower := finiteDensity_le S hn0
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end CoverFive.BJR
