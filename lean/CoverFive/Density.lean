import CoverFive.Lower
import CoverFive.PeriodCount

namespace CoverFive
open Filter

/-- The interval starts may vary. Every center set, including nonperiodic sets,
is admitted whenever its indicated asymptotic density exists. -/
def HasFrequency (T : Set ℤ) (start : ℕ → ℤ) (len : ℕ → ℕ) (δ : ℝ) : Prop :=
  Tendsto (fun n => (intervalCount T (start n) (len n) : ℝ) / (len n : ℝ)) atTop (nhds δ)

def HasDensity (T : Set ℤ) (δ : ℝ) : Prop :=
  HasFrequency T (fun n => -(n : ℤ)) (fun n => 2*n+1) δ

def HasRightDensity (T : Set ℤ) (δ : ℝ) : Prop :=
  HasFrequency T (fun _ => 0) (fun n => n) δ

/-- Here δ≥0 is the usual codomain restriction on densities. -/
def densityValues (S : Finset ℤ) : Set ℝ :=
  {δ | 0 ≤ δ ∧ ∃ T : Set ℤ, Covers S T ∧ HasDensity T δ}

noncomputable def coveringDensity (S : Finset ℤ) : ℝ := sInf (densityValues S)

theorem periodic_frequency {q : ℕ} (hq : 0 < q) {C : Finset ℕ} (hC : C ⊆ Finset.range q)
    (start : ℕ → ℤ) (len : ℕ → ℕ) (hlen : ∀ n, n ≤ len n) :
    HasFrequency (periodSet q C) start len ((C.card : ℝ)/q) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (((C.card : ℝ)+1)/ε)
  refine ⟨k+1, fun n hn => ?_⟩
  have hn' := hlen n
  have hn₀ : 0 < len n := by omega
  have hkn : (k : ℝ) ≤ len n := by exact_mod_cast (show k ≤ len n by omega)
  have hlarge : (C.card : ℝ) + 1 < (k : ℝ)*ε := (div_lt_iff₀ hε).mp hk
  have hlt : (C.card : ℝ) < (len n : ℝ)*ε := by nlinarith [mul_le_mul_of_nonneg_right hkn hε.le]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hnR : (0:ℝ) < len n := by exact_mod_cast hn₀
  have hd := abs_le.mp (period_discrepancy hq hC (start n) (len n))
  have h₁ : -((q:ℝ)*C.card) ≤ (q:ℝ)*intervalCount (periodSet q C) (start n) (len n) - (len n:ℝ)*C.card := by exact_mod_cast hd.1
  have h₂ : (q:ℝ)*intervalCount (periodSet q C) (start n) (len n) - (len n:ℝ)*C.card ≤ (q:ℝ)*C.card := by exact_mod_cast hd.2
  have heq : (intervalCount (periodSet q C) (start n) (len n) : ℝ) / len n - C.card / (q:ℝ) =
      ((q:ℝ)*intervalCount (periodSet q C) (start n) (len n)-(len n:ℝ)*C.card) / ((len n:ℝ)*q) := by
    field_simp <;> ring
  rw [Real.dist_eq, heq, abs_lt, lt_div_iff₀ (mul_pos hnR hqR), div_lt_iff₀ (mul_pos hnR hqR)]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hlt hqR]

/-- A uniform interval bound implies the lower bound for any drifting family of
intervals whose lengths dominate its index. In particular both density
conventions in this project apply, with no periodicity assumption. -/
theorem lower_frequency {T : Set ℤ} (h : Covers s0 T) (start : ℕ → ℤ) (len : ℕ → ℕ)
    (hlen : ∀ n, n ≤ len n) {δ : ℝ} (hδ : HasFrequency T start len δ) : (3:ℝ)/11 ≤ δ := by
  by_contra! hlt
  let ε := ((3:ℝ)/11-δ)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hδ ε he
  obtain ⟨m, hm⟩ := exists_nat_gt (24 / (11*ε))
  let n := k+m+1
  have hkn : k ≤ n := by dsimp [n]; omega
  have hmn : m < len n := by have := hlen n; dsimp [n] at *; omega
  have hn₀ : 0 < len n := by omega
  have hnR : (0:ℝ) < len n := by exact_mod_cast hn₀
  have hmR : (m:ℝ) < len n := by exact_mod_cast hmn
  have hh := (div_lt_iff₀ (show 0 < 11*ε by positivity)).mp hm
  have hb : 3*(len n:ℝ) ≤ 11*intervalCount T (start n) (len n)+24 := by
    exact_mod_cast lower_interval h (start n) (len n)
  have ht := hk n hkn
  rw [Real.dist_eq, abs_lt] at ht
  have hu : (intervalCount T (start n) (len n) : ℝ) / len n < δ+ε := by linarith [ht.2]
  have hc := (div_lt_iff₀ hnR).mp hu
  have e : δ + ε = (3:ℝ)/11 - ε := by dsimp [ε]; ring
  rw [e] at hc
  nlinarith [mul_lt_mul_of_pos_right hmR (show 0 < 11*ε by positivity)]

theorem s0_lower_density {T : Set ℤ} (h : Covers s0 T) {δ : ℝ} (hδ : HasDensity T δ) :
    (3:ℝ)/11 ≤ δ := lower_frequency h _ _ (fun n => by omega) hδ

theorem s0_lower_rightDensity {T : Set ℤ} (h : Covers s0 T) {δ : ℝ} (hδ : HasRightDensity T δ) :
    (3:ℝ)/11 ≤ δ := lower_frequency h _ _ (fun n => by omega) hδ

theorem s0_attained : Covers s0 (periodSet 11 centers11) ∧ HasDensity (periodSet 11 centers11) (3/11) :=
  ⟨s0_periodic, by
    have h := periodic_frequency (q := 11) (C := centers11) (by decide) (by decide)
      (fun n => -(n:ℤ)) (fun n => 2*n+1) (fun n => by dsimp; omega)
    simpa only [show centers11.card = 3 by decide, Nat.cast_ofNat] using h⟩

theorem density_le_of_periodicBound {S : Finset ℤ} (h : PeriodicBound S) :
    coveringDensity S ≤ (3:ℝ)/11 := by
  obtain ⟨q,hq,C,hC,hcost,hcov⟩ := h
  have hp := periodic_frequency hq hC (fun n => -(n:ℤ)) (fun n => 2*n+1) (fun n => by dsimp; omega)
  have hm : (C.card : ℝ)/q ∈ densityValues S := ⟨by positivity, _, hcov, hp⟩
  have hcostR : 11*(C.card : ℝ) ≤ 3*q := by exact_mod_cast hcost
  apply le_trans (csInf_le (show BddBelow (densityValues S) from ⟨0, fun _ h => h.1⟩) hm)
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  apply (div_le_iff₀ hqR).mpr
  linarith

theorem s0_density_eq : coveringDensity s0 = (3:ℝ)/11 := by
  apply le_antisymm (density_le_of_periodicBound s0_periodicBound)
  refine le_csInf ⟨3/11, by norm_num, _, s0_attained.1, s0_attained.2⟩ ?_
  rintro δ ⟨_,T,h,hδ⟩
  exact s0_lower_density h hδ

def UniversalPeriodicUpper : Prop := ∀ S : Finset ℤ, S.card = 5 → PeriodicBound S

def FivePointMaximum : Prop :=
  IsGreatest {δ : ℝ | ∃ S : Finset ℤ, S.card = 5 ∧ coveringDensity S = δ} (3/11)

/-- This implication records the precise remaining universal upper-bound obligation. -/
theorem maximum_of_periodicUpper (h : UniversalPeriodicUpper) : FivePointMaximum := by
  refine ⟨⟨s0, s0_card, s0_density_eq⟩, ?_⟩
  rintro δ ⟨S,hS,rfl⟩
  exact density_le_of_periodicBound (h S hS)

end CoverFive
