import CoverFive.Basic
import Mathlib.Data.Int.ModEq

namespace CoverFive

/-- Half-open intervals concatenate at their common integer endpoint. -/
theorem intervalCount_add (T : Set ℤ) (a : ℤ) (m n : ℕ) :
    intervalCount T a (m+n) = intervalCount T a m + intervalCount T (a+m) n := by
  classical
  simp only [intervalCount, Finset.sum_range_add, Nat.cast_add, add_assoc]

private def residue (q : ℕ) (z : ℤ) : ℕ := (z % (q : ℤ)).toNat

private theorem cast_residue {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (residue q z : ℤ) = z % (q : ℤ) := by
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hq'))

private theorem residue_lt {q : ℕ} (hq : 0 < q) (z : ℤ) : residue q z < q := by
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have h := Int.emod_lt_of_pos z hq'
  have hr := cast_residue hq z
  omega

/-- A full period contains each allowed residue once, for every integer start. -/
theorem count_period {q : ℕ} (hq : 0 < q) {C : Finset ℕ}
    (hC : C ⊆ Finset.range q) (a : ℤ) : intervalCount (periodSet q C) a q = C.card := by
  classical
  let R : ℕ → ℕ := fun i => residue q (a+i)
  let A := (Finset.range q).filter (fun i => R i ∈ C)
  have hc : intervalCount (periodSet q C) a q = A.card := by
    calc
      _ = ∑ i ∈ Finset.range q, if R i ∈ C then (1 : ℕ) else 0 := by
        unfold intervalCount
        apply Finset.sum_congr rfl
        intro i _
        have hiff : a+(i:ℤ) ∈ periodSet q C ↔ R i ∈ C := Iff.rfl
        by_cases h : R i ∈ C
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun hx => h (hiff.mp hx)), if_neg h]
      _ = A.card := by
        simpa [A] using (Finset.sum_filter (s := Finset.range q) (fun i => R i ∈ C)
          (fun _ => (1:ℕ))).symm
  rw [hc]
  apply Finset.card_bij (fun i _ => R i)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hmod : (a+(i:ℤ)) ≡ (a+(j:ℤ)) [ZMOD (q:ℤ)] := by
      change (a+(i:ℤ)) % (q:ℤ) = (a+(j:ℤ)) % (q:ℤ)
      rw [← cast_residue hq, ← cast_residue hq]
      exact congrArg (fun z : ℕ => (z:ℤ)) he
    have base := Int.ModEq.add_left_cancel' a hmod
    have hnat : i ≡ j [MOD q] := Int.natCast_modEq_iff.mp base
    change i % q = j % q at hnat
    simpa only [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hnat
  · intro w hw
    have hw' := Finset.mem_range.mp (hC hw)
    let i := residue q ((w:ℤ)-a)
    have hc' : (i:ℤ) = ((w:ℤ)-a) % (q:ℤ) := cast_residue hq _
    have hpre : R i = w := by
      have hm := (Int.mod_modEq ((w:ℤ)-a) (q:ℤ)).add_left a
      have hwZ : (w:ℤ) < q := by exact_mod_cast hw'
      have hh : ((w:ℤ) % (q:ℤ)) = w := Int.emod_eq_of_lt (by positivity) hwZ
      change (a + (((w : ℤ)-a) % (q:ℤ))) % (q:ℤ) =
        (a+((w:ℤ)-a)) % (q:ℤ) at hm
      have heZ : (R i : ℤ) = (w:ℤ) := by
        change (residue q (a+(i:ℤ)) : ℤ) = (w:ℤ)
        rw [cast_residue hq, hc', hm, show a+((w:ℤ)-a) = (w:ℤ) by ring, hh]
      exact_mod_cast heZ
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (residue_lt hq _), (by rw [hpre]; exact hw)⟩, hpre⟩

theorem count_period_multiple {q : ℕ} (hq : 0 < q) {C : Finset ℕ}
    (hC : C ⊆ Finset.range q) (a : ℤ) (m : ℕ) :
    intervalCount (periodSet q C) a (m*q) = m*C.card := by
  induction m with
  | zero => simp [intervalCount]
  | succ m ih =>
    rw [Nat.succ_mul, intervalCount_add, ih, count_period hq hC, Nat.succ_mul]

/-- The frequency error after scaling by the period, uniformly over all starts. -/
theorem period_discrepancy {q : ℕ} (hq : 0<q) {C : Finset ℕ}
    (hC : C ⊆ Finset.range q) (a : ℤ) (n : ℕ) :
    |(q : ℤ) * intervalCount (periodSet q C) a n - (n : ℤ) * C.card| ≤
      q * (C.card : ℤ) := by
  let m := n/q
  let r := n%q
  let t := a+(m*q : ℕ)
  let u := intervalCount (periodSet q C) t r
  have hr : r ≤ q := (Nat.mod_lt _ hq).le
  have hn : n = m*q+r := by
    simpa [m, r, Nat.mul_comm] using (Nat.div_add_mod n q).symm
  have hnZ : (n : ℤ) = (m:ℤ)*q+r := by exact_mod_cast hn
  have hc : intervalCount (periodSet q C) a n = m*C.card + u := by
    calc
      _ = intervalCount (periodSet q C) a (m*q+r) := congrArg _ hn
      _ = _ := by simp only [intervalCount_add, count_period_multiple hq hC, u, t]
  have hu : u ≤ C.card := by
    have hsplit := intervalCount_add (periodSet q C) t r (q-r)
    rw [Nat.add_sub_of_le hr, count_period hq hC] at hsplit
    dsimp [u]
    omega
  have huZ : (u:ℤ) ≤ C.card := by exact_mod_cast hu
  have hrZ : (r:ℤ) ≤ q := by exact_mod_cast hr
  have limit_u := mul_le_mul_of_nonneg_left huZ (show (0:ℤ) ≤ q by positivity)
  have limit_r := mul_le_mul_of_nonneg_right hrZ (show (0:ℤ) ≤ C.card by positivity)
  have nonneg_u : (0:ℤ) ≤ (q:ℤ)*u := by positivity
  have nonneg_r : (0:ℤ) ≤ (r:ℤ)*C.card := by positivity
  rw [hc, Nat.cast_add, Nat.cast_mul, hnZ]
  have he : (q:ℤ)*((m:ℤ)*C.card+u) - ((m:ℤ)*q+r)*C.card =
      (q:ℤ)*u - (r:ℤ)*C.card := by ring
  rw [he, abs_le]
  omega

end CoverFive
