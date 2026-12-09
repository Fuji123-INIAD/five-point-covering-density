import CoverFive.Lower
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

namespace CoverFive
open Filter

theorem intervalCount_le (T : Set ℤ) (a : ℤ) (n : ℕ) : intervalCount T a n ≤ n := by
  classical
  calc
    intervalCount T a n ≤ ∑ _i ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split <;> decide
    _ = n := by simp

/-- Uniform eventual lower density. The threshold works at every location. -/
theorem s0_lower_uniform {T : Set ℤ} (hc : Covers s0 T) {r : ℝ} (hr : r < 3/11) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℤ, r ≤ (intervalCount T a n : ℝ) / n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (24/((3:ℝ)-11*r))
  refine ⟨N+1, fun n hn a => ?_⟩
  have hgap : 0 < (3:ℝ)-11*r := by linarith
  have hbig := (div_lt_iff₀ hgap).mp hN
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hcount : 3*(n:ℝ) ≤ 11*intervalCount T a n+24 := by exact_mod_cast lower_interval hc a n
  apply (le_div_iff₀ hn').mpr
  nlinarith [mul_le_mul_of_nonneg_right hNn hgap.le]

/-- Even a cover with oscillating frequencies has lower limit at least 3/11,
uniformly for arbitrary choices of the interval origins. -/
theorem s0_liminf {T : Set ℤ} (hc : Covers s0 T) (start : ℕ → ℤ) (len : ℕ → ℕ)
    (hlen : ∀ n, n ≤ len n) :
    (3:ℝ)/11 ≤ liminf (fun n => (intervalCount T (start n) (len n) : ℝ) / (len n:ℝ)) atTop := by
  let f := fun n => (intervalCount T (start n) (len n) : ℝ) / (len n:ℝ)
  have ub (n : ℕ) : f n ≤ 1 := by
    dsimp [f]
    by_cases hz : len n = 0
    · simp [hz]
    · have hpos : (0:ℝ)<len n := by exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ hpos).mpr
      simpa only [one_mul] using (show (intervalCount T (start n) (len n):ℝ) ≤ len n by
        exact_mod_cast intervalCount_le T (start n) (len n))
  have lb (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  apply (le_liminf_iff' (isCoboundedUnder_ge_of_le atTop ub)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall lb))).mpr
  intro r hr
  obtain ⟨N,hN⟩ := s0_lower_uniform hc hr
  exact eventually_atTop.mpr ⟨N, fun n hn => hN (len n) (hn.trans (hlen n)) (start n)⟩

end CoverFive
