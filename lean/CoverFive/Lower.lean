import CoverFive.Basic
import CoverFive.Potential

/-! The physical center set determines the entire walk. No periodicity or
boundary condition on the initial eight bits is used. -/

namespace CoverFive
namespace Lower

noncomputable def hit (T : Set ℤ) (x : ℤ) : Bool := by
  classical
  exact decide (x ∈ T)

@[simp] theorem hit_true {T : Set ℤ} {x : ℤ} : hit T x = true ↔ x ∈ T := by
  classical
  simp [hit]

/-- Word immediately before deciding whether x is a center. -/
noncomputable def history (T : Set ℤ) (x : ℤ) : Word :=
  ⟨hit T (x-8), hit T (x-7), hit T (x-6), hit T (x-5),
   hit T (x-4), hit T (x-3), hit T (x-2), hit T (x-1)⟩

theorem history_succ (T : Set ℤ) (x : ℤ) :
    history T (x+1) = advance (history T x) (hit T x) := by
  simp only [history, advance, show x+1-8=x-7 by omega, show x+1-7=x-6 by omega,
    show x+1-6=x-5 by omega, show x+1-5=x-4 by omega, show x+1-4=x-3 by omega,
    show x+1-3=x-2 by omega, show x+1-2=x-1 by omega, show x+1-1=x by omega]

/-- Coverage of the integer x is exactly admissibility of its physical window. -/
theorem legal_iff {T : Set ℤ} (x : ℤ) :
    Legal (history T x) (hit T x) ↔ ∃ s ∈ s0, x - s ∈ T := by
  simp [Legal, history, s0]

private theorem hit_set (b : ℤ → Bool) (x : ℤ) : hit {j | b j = true} x = b x := by
  classical
  cases hb : b x <;> simp [hit, hb]

/-- Eight shifts erase every arbitrary initial history, so any bi-infinite state path
with the given edge labels is the actual eight-bit history of those labels. -/
theorem recover_history (w : ℤ → Word) (b : ℤ → Bool)
    (h : ∀ j, w (j+1) = advance (w j) (b j)) (x : ℤ) :
    w x = history {j | b j = true} x := by
  have e1 : w x = advance (w (x-1)) (b (x-1)) := by
    simpa only [show x-1+1=x by omega] using h (x-1)
  have e2 : w (x-1) = advance (w (x-2)) (b (x-2)) := by
    simpa only [show x-2+1=(x-1) by omega] using h (x-2)
  have e3 : w (x-2) = advance (w (x-3)) (b (x-3)) := by
    simpa only [show x-3+1=(x-2) by omega] using h (x-3)
  have e4 : w (x-3) = advance (w (x-4)) (b (x-4)) := by
    simpa only [show x-4+1=(x-3) by omega] using h (x-4)
  have e5 : w (x-4) = advance (w (x-5)) (b (x-5)) := by
    simpa only [show x-5+1=(x-4) by omega] using h (x-5)
  have e6 : w (x-5) = advance (w (x-6)) (b (x-6)) := by
    simpa only [show x-6+1=(x-5) by omega] using h (x-6)
  have e7 : w (x-6) = advance (w (x-7)) (b (x-7)) := by
    simpa only [show x-7+1=(x-6) by omega] using h (x-7)
  have e8 : w (x-7) = advance (w (x-8)) (b (x-8)) := by
    simpa only [show x-8+1=(x-7) by omega] using h (x-8)
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [advance, history, hit_set]

/-- A bi-infinite bit sequence covers the integers exactly when it labels a legal walk.
This reverse direction also reconstructs the center set for nonperiodic walks. -/
theorem covering_iff_walk (b : ℤ → Bool) :
    Covers s0 {j | b j = true} ↔
      ∃ w : ℤ → Word, (∀ j, w (j+1) = advance (w j) (b j)) ∧
        (∀ j, Legal (w j) (b j)) := by
  constructor
  · intro h
    refine ⟨history {j | b j = true}, ?_, ?_⟩
    · intro j
      simpa only [hit_set] using history_succ {j | b j = true} j
    · intro j
      simpa only [hit_set] using (legal_iff (T := {j | b j = true}) j).mpr (h j)
  · rintro ⟨w, hstep, he⟩ j
    apply (legal_iff (T := {j | b j = true}) j).mp
    rw [hit_set, ← recover_history w b hstep j]
    exact he j

theorem physical_step {T : Set ℤ} (h : Covers s0 T) (x : ℤ) :
    3 + potential (history T (x+1)) ≤ 11 * ((hit T x).toNat : ℤ) + potential (history T x) := by
  rw [history_succ]
  exact legal_edge _ _ ((legal_iff x).mpr (h x))

/-- Sum the physical edges from a to a+n−1; the two endpoint potentials remain. -/
theorem telescope {T : Set ℤ} (h : Covers s0 T) (a : ℤ) (n : ℕ) :
    3 * (n : ℤ) + potential (history T (a+n)) ≤
      11 * (intervalCount T a n : ℤ) + potential (history T a) := by
  classical
  induction n with
  | zero => simp [intervalCount]
  | succ n ih =>
    have he := physical_step h (a+n)
    have hc : intervalCount T a (n+1) =
        intervalCount T a n + (hit T (a+n)).toNat := by
      simp only [intervalCount, Finset.sum_range_succ]
      by_cases hb : a+(n:ℤ) ∈ T <;> simp [hit, hb]
    have hcZ : (intervalCount T a (n+1) : ℤ) =
        (intervalCount T a n : ℤ) + ((hit T (a+n)).toNat : ℤ) := by exact_mod_cast hc
    rw [hcZ, Nat.cast_succ, ← add_assoc a (n:ℤ) 1]
    linarith

end Lower

/-- Every interval [a,a+n) of every covering set satisfies the sharp asymptotic
lower bound. The constant 24 applies simultaneously to all starting points. -/
theorem lower_interval {T : Set ℤ} (h : Covers s0 T) (a : ℤ) (n : ℕ) :
    3 * n ≤ 11 * intervalCount T a n + 24 := by
  have hpath := Lower.telescope h a n
  have hend := (Lower.potential_bounds (Lower.history T (a+n))).1
  have hstart := (Lower.potential_bounds (Lower.history T a)).2
  omega

end CoverFive
