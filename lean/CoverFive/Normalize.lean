import CoverFive.Basic
import Mathlib.Data.Int.ModEq

namespace CoverFive

/-- Moving the shape by a constant preserves coverage by the same centers. -/
theorem periodicBound_translate {S : Finset ℤ} (h : PeriodicBound S) (t : ℤ) :
    PeriodicBound (S.image (fun s => t+s)) := by
  obtain ⟨q,hq,C,hC,hsize,hcov⟩ := h
  refine ⟨q,hq,C,hC,hsize,?_⟩
  intro x
  obtain ⟨s,hs,ht⟩ := hcov (x-t)
  exact ⟨t+s, Finset.mem_image.mpr ⟨s,hs,rfl⟩, by simpa only [sub_sub] using ht⟩

/-- Reflection changes each center residue c to −c modulo the same period. -/
theorem periodicBound_reflect {S : Finset ℤ} (h : PeriodicBound S) :
    PeriodicBound (S.image (fun s => -s)) := by
  obtain ⟨q,hq,C,_,hsize,hcov⟩ := h
  let f := fun c : ℕ => ((-(c:ℤ)) % (q:ℤ)).toNat
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hcard : (C.image f).card ≤ C.card := Finset.card_image_le
  refine ⟨q, hq, C.image f, ?_, by omega, ?_⟩
  · intro w hw
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    apply Finset.mem_range.mpr
    have hu := Int.emod_lt_of_pos (-(c:ℤ)) hq'
    have hl := Int.emod_nonneg (-(c:ℤ)) (ne_of_gt hq')
    dsimp [f]
    omega
  · intro x
    obtain ⟨s,hs,ht⟩ := hcov (-x)
    refine ⟨-s, Finset.mem_image.mpr ⟨s,hs,rfl⟩, ?_⟩
    change (((x- -s) % (q:ℤ)).toNat) ∈ C.image f
    change (((-x-s) % (q:ℤ)).toNat) ∈ C at ht
    refine Finset.mem_image.mpr ⟨_,ht,?_⟩
    dsimp [f]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hq'))]
    apply congrArg Int.toNat
    have hh := Int.neg_modEq_neg.mpr (Int.mod_modEq (-x-s) (q:ℤ))
    change -((-x-s) % (q:ℤ)) % (q:ℤ) = -(-x-s) % (q:ℤ) at hh
    simpa only [show -(-x-s) = x- -s by ring] using hh

private theorem digit_lt {q g c j : ℕ} (hc : c < q) (hj : j < g) : g*c+j < q*g := by
  calc
    g*c+j < g*c+g := Nat.add_lt_add_left hj _
    _ = (c+1)*g := by ring
    _ ≤ q*g := Nat.mul_le_mul_right g hc

/-- Lift a positive dilation by copying the center word into all g residue
classes. A center in class j has the form g*c+j in the period q*g. -/
theorem periodicBound_dilate {S : Finset ℤ} (h : PeriodicBound S) {g : ℕ} (hg : 0<g) :
    PeriodicBound (S.image (fun s => (g:ℤ)*s)) := by
  obtain ⟨q,hq,C,hC,hsize,hcov⟩ := h
  let encode : ℕ × ℕ → ℕ := fun p => g*p.1 + p.2
  let D := (C ×ˢ Finset.range g).image encode
  have hgZ : (0:ℤ) < g := by exact_mod_cast hg
  have hqZ : (0:ℤ) < q := by exact_mod_cast hq
  have hd : D ⊆ Finset.range (q*g) := by
    intro d hd
    obtain ⟨⟨c,j⟩,hpair,rfl⟩ := Finset.mem_image.mp hd
    have hparts := Finset.mem_product.mp hpair
    exact Finset.mem_range.mpr (digit_lt (Finset.mem_range.mp (hC hparts.1))
      (Finset.mem_range.mp hparts.2))
  have hD : D.card ≤ C.card*g := by
    simpa [D] using (Finset.card_image_le (f := encode) (s := C ×ˢ Finset.range g))
  have bound : 11*D.card ≤ 3*(q*g) := calc
    11*D.card ≤ 11*(C.card*g) := Nat.mul_le_mul_left _ hD
    _ = (11*C.card)*g := by ring
    _ ≤ (3*q)*g := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring
  refine ⟨q*g, Nat.mul_pos hq hg, D, hd, bound, ?_⟩
  intro x
  let y := x/(g:ℤ)
  obtain ⟨s,hs,ht⟩ := hcov y
  let c := ((y-s) % (q:ℤ)).toNat
  let j := (x % (g:ℤ)).toNat
  change c ∈ C at ht
  have hcz : (c:ℤ) = (y-s) % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hqZ))
  have hjz : (j:ℤ) = x % (g:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hgZ))
  have hj : j < g := by have := Int.emod_lt_of_pos x hgZ; omega
  have hc := Finset.mem_range.mp (hC ht)
  let d := g*c+j
  have hmem : d ∈ D := Finset.mem_image.mpr
    ⟨(c,j), Finset.mem_product.mpr ⟨ht, Finset.mem_range.mpr hj⟩, rfl⟩
  have hlt : d < q*g := digit_lt hc hj
  have hltZ : (d:ℤ) < (q*g:ℕ) := by exact_mod_cast hlt
  have hrepr : x - (g:ℤ)*s = (d:ℤ) + (q*g:ℕ) * ((y-s)/(q:ℤ)) := by
    have hx := Int.emod_add_ediv x (g:ℤ)
    have hy := Int.emod_add_ediv (y-s) (q:ℤ)
    change x % (g:ℤ) + (g:ℤ)*y = x at hx
    dsimp [d]
    push_cast
    rw [hcz,hjz]
    linear_combination -hx - (g:ℤ)*hy
  refine ⟨(g:ℤ)*s, Finset.mem_image.mpr ⟨s,hs,rfl⟩, ?_⟩
  change (((x-(g:ℤ)*s) % (q*g:ℕ)).toNat) ∈ D
  rw [hrepr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hltZ]
  simpa using hmem

end CoverFive
