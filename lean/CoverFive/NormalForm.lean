import CoverFive.Normalize
import Mathlib.Data.Finset.Sort

/-! Reduction of every five-element integer shape to an increasing primitive
tuple in the weak reflection half. No minimum-density optimizer is assumed. -/

namespace CoverFive

def fiveSet (a b c d : ℕ) : Finset ℤ := {0, (a:ℤ), (b:ℤ), (c:ℤ), (d:ℤ)}

def NormalizedUpper : Prop := ∀ a b c d : ℕ, 0<a → a<b → b<c → c<d →
  Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1 → a ≤ d-c → PeriodicBound (fiveSet a b c d)

/-- Restrict the primitive normal form by a predicate on its diameter. -/
def NormalizedUpperOn (P : ℕ → Prop) : Prop := ∀ a b c d : ℕ, P d →
  0<a → a<b → b<c → c<d → Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1 →
  a ≤ d-c → PeriodicBound (fiveSet a b c d)

private theorem lift_gcd {P : ℕ → Prop} (down : ∀ n m, n≤m → P m → P n)
    (H : NormalizedUpperOn P) {a b c d : ℕ} (hd : P d)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hw : a ≤ d-c) :
    PeriodicBound (fiveSet a b c d) := by
  let ab := Nat.gcd a b
  let abc := Nat.gcd ab c
  let g := Nat.gcd abc d
  have hgabc : g ∣ abc := Nat.gcd_dvd_left _ _
  have habc : abc ∣ ab := Nat.gcd_dvd_left _ _
  have hgA : g ∣ a := dvd_trans (dvd_trans hgabc habc) (Nat.gcd_dvd_left _ _)
  have hgB : g ∣ b := dvd_trans (dvd_trans hgabc habc) (Nat.gcd_dvd_right _ _)
  have hgC : g ∣ c := dvd_trans hgabc (Nat.gcd_dvd_right _ _)
  have hgD : g ∣ d := Nat.gcd_dvd_right _ _
  obtain ⟨A, hA⟩ := hgA
  obtain ⟨B, hB⟩ := hgB
  obtain ⟨C, hC⟩ := hgC
  obtain ⟨D, hD⟩ := hgD
  have hpos : 0 < g*A := hA ▸ ha
  have hg : 0<g := Nat.pos_of_mul_pos_right hpos
  have hA0 : 0<A := Nat.pos_of_mul_pos_left hpos
  have strictFactor {x y : ℕ} (hxy : g*x < g*y) : x < y := by
    apply lt_of_not_ge
    intro hyx
    exact (not_le_of_gt hxy) (Nat.mul_le_mul_left g hyx)
  have hAB : A<B := strictFactor (by rwa [←hA, ←hB])
  have hBC : B<C := strictFactor (by rwa [←hB, ←hC])
  have hCD : C<D := strictFactor (by rwa [←hC, ←hD])
  have hsum : A+C ≤ D := (Nat.mul_le_mul_left_iff hg).mp (by rw [Nat.mul_add, ←hA, ←hC, ←hD]; omega)
  have hexp : g = g * Nat.gcd (Nat.gcd (Nat.gcd A B) C) D := calc
    g = Nat.gcd (Nat.gcd (Nat.gcd a b) c) d := rfl
    _ = _ := by rw [hA,hB,hC,hD,Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left]
  have hone : Nat.gcd (Nat.gcd (Nat.gcd A B) C) D = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa using hexp.symm
  have hDd : D≤d := calc
    D = 1*D := (one_mul _).symm
    _ ≤ g*D := Nat.mul_le_mul_right D hg
    _ = d := hD.symm
  have h := periodicBound_dilate (H A B C D (down D d hDd hd) hA0 hAB hBC hCD hone (by omega)) hg
  have he : (fiveSet A B C D).image (fun s => (g:ℤ)*s) = fiveSet a b c d := by
    simp [fiveSet, hA,hB,hC,hD]
  exact he ▸ h

private theorem lift_reflection {P : ℕ → Prop} (down : ∀ n m, n≤m → P m → P n)
    (H : NormalizedUpperOn P) {a b c d : ℕ} (hd : P d)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) :
    PeriodicBound (fiveSet a b c d) := by
  by_cases hw : a ≤ d-c
  · exact lift_gcd down H hd ha hab hbc hcd hw
  have h := lift_gcd (a := d-c) (b := d-b) (c := d-a) (d := d)
    down H hd (by omega) (by omega) (by omega) (by omega) (by omega)
  have ht := periodicBound_translate (periodicBound_reflect h) (d:ℤ)
  have hSet : ((fiveSet (d-c) (d-b) (d-a) d).image (fun z => -z)).image
      (fun z => (d:ℤ)+z) = fiveSet a b c d := by
    ext z
    simp [fiveSet, Nat.cast_sub (show c≤d by omega), Nat.cast_sub (show b≤d by omega),
      Nat.cast_sub (show a≤d by omega)] <;> omega
  exact hSet ▸ ht

/-- Sorting and affine normalization preserve a downward-closed diameter
restriction. The pairwise differences are measured in the original integer set. -/
theorem periodicBound_on_of_normalized {P : ℕ → Prop} (down : ∀ n m, n≤m → P m → P n)
    (H : NormalizedUpperOn P) (S : Finset ℤ) (hS : S.card = 5)
    (span : ∀ x ∈ S, ∀ y ∈ S, P (y-x).toNat) :
    PeriodicBound S := by
  let f := S.orderEmbOfFin hS
  have h01 : f 0 < f 1 := f.strictMono (by decide)
  have h12 : f 1 < f 2 := f.strictMono (by decide)
  have h23 : f 2 < f 3 := f.strictMono (by decide)
  have h34 : f 3 < f 4 := f.strictMono (by decide)
  let a := (f 1-f 0).toNat
  let b := (f 2-f 0).toNat
  let c := (f 3-f 0).toNat
  let d := (f 4-f 0).toNat
  have hA : (a:ℤ) = f 1-f 0 := Int.toNat_of_nonneg (by omega)
  have hB : (b:ℤ) = f 2-f 0 := Int.toNat_of_nonneg (by omega)
  have hC : (c:ℤ) = f 3-f 0 := Int.toNat_of_nonneg (by omega)
  have hD : (d:ℤ) = f 4-f 0 := Int.toNat_of_nonneg (by omega)
  have hspan : P d := span (f 0) (S.orderEmbOfFin_mem hS 0) (f 4) (S.orderEmbOfFin_mem hS 4)
  have hr := lift_reflection (a:=a) (b:=b) (c:=c) (d:=d) down H hspan
    (by omega) (by omega) (by omega) (by omega)
  have ht := periodicBound_translate hr (f 0)
  have hu : (Finset.univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide
  have hs : S = {f 0, f 1, f 2, f 3, f 4} := by
    calc
      S = Finset.univ.image f := (Finset.image_orderEmbOfFin_univ S hS).symm
      _ = _ := by rw [hu]; simp
  have he : (fiveSet a b c d).image (fun z => f 0+z) = S := by
    rw [hs]
    ext z
    simp [fiveSet, hA, hB, hC, hD] <;> omega
  exact he ▸ ht

/-- Unrestricted specialization, retaining the original theorem interface. -/
theorem periodicBound_all_of_normalized (H : NormalizedUpper) (S : Finset ℤ) (hS : S.card = 5) :
    PeriodicBound S :=
  periodicBound_on_of_normalized (P:=fun _ => True) (fun _ _ _ _ => trivial)
    (fun a b c d _ => H a b c d) S hS (fun _ _ _ _ => trivial)

end CoverFive
