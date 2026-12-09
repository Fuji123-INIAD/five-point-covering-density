import Mathlib.Tactic

namespace CoverFive

/-- Every integer is a translate of an element of S by some center in T. -/
def Covers (S : Finset ℤ) (T : Set ℤ) : Prop :=
  ∀ x : ℤ, ∃ s ∈ S, x - s ∈ T

def s0 : Finset ℤ := {0, 1, 3, 4, 8}

noncomputable def intervalCount (T : Set ℤ) (a : ℤ) (n : ℕ) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range n, if a + (i : ℤ) ∈ T then 1 else 0

def periodSet (q : ℕ) (C : Finset ℕ) : Set ℤ := {x | (x % (q : ℤ)).toNat ∈ C}

def PeriodicBound (S : Finset ℤ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ C : Finset ℕ, C ⊆ Finset.range q ∧
    11 * C.card ≤ 3 * q ∧ Covers S (periodSet q C)

theorem covers_of_residues {q : ℕ} {C : Finset ℕ} {S : Finset ℤ} (hq : 0 < q)
    (h : ∀ r ∈ Finset.range q, ∃ s ∈ S, (((r : ℤ) - s) % (q : ℤ)).toNat ∈ C) :
    Covers S (periodSet q C) := by
  intro x
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h₀ := Int.emod_nonneg x (ne_of_gt hq')
  have h₁ := Int.emod_lt_of_pos x hq'
  obtain ⟨s, hs, hr⟩ := h (x % (q : ℤ)).toNat (Finset.mem_range.mpr (by omega))
  refine ⟨s, hs, ?_⟩
  change ((x-s) % (q : ℤ)).toNat ∈ C
  rw [Int.toNat_of_nonneg h₀] at hr
  have hm : ((x % (q : ℤ)) - s) % (q : ℤ) = (x-s) % (q : ℤ) := by
    rw [Int.sub_emod (x % (q : ℤ)) s, Int.emod_emod, ← Int.sub_emod]
  rwa [hm] at hr

theorem periodSet_add (q : ℕ) (C : Finset ℕ) (x : ℤ) :
    x + (q : ℤ) ∈ periodSet q C ↔ x ∈ periodSet q C := by
  simp [periodSet]

theorem s0_card : s0.card = 5 := by decide

def centers11 : Finset ℕ := {0, 1, 6}

theorem s0_periodic : Covers s0 (periodSet 11 centers11) := by
  apply covers_of_residues (by decide)
  have h : ∀ r : Fin 11, ∃ s ∈ s0, (((r.val : ℤ)-s)%11).toNat ∈ centers11 := by decide
  exact fun r hr => h ⟨r, Finset.mem_range.mp hr⟩

theorem s0_periodicBound : PeriodicBound s0 :=
  ⟨11, by decide, centers11, by decide, by decide, s0_periodic⟩

end CoverFive
