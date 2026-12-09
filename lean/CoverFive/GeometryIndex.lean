import CoverFive.Geometry
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

namespace CoverFive.Geometry

/-- The cyclic direction in the finite torus of side rd. Its quotient is the
residue model of ℤ³/(r(dℤ³+ℤv)). -/
def torusDirection (r d : ℕ) (v : Fin 3 → ℤ) : Fin 3 → ZMod (r*d) :=
  fun i => (((r:ℤ)*v i : ℤ) : ZMod (r*d))

private theorem bezout_cancel {v : Fin 3 → ℤ} {d : ℕ} (hp : Primitive v d)
    {t : ℤ} (ht : ∀ i, (d:ℤ) ∣ t*v i) : (d:ℤ) ∣ t := by
  obtain ⟨z,w,hw⟩ := hp
  choose y hy using ht
  refine ⟨z 0*y 0 + z 1*y 1 + z 2*y 2 + w*t, ?_⟩
  linear_combination -t*hw + z 0*hy 0 + z 1*hy 1 + z 2*hy 2

theorem torus_period {r d : ℕ} (hr : 0 < r) (v : Fin 3 → ℤ) (hp : Primitive v d)
    (t : ℤ) : t • torusDirection r d v = 0 ↔ (d:ℤ) ∣ t := by
  constructor
  · intro h
    apply bezout_cancel hp
    intro i
    have hc := congrFun h i
    change t • torusDirection r d v i = 0 at hc
    have hz : (((t*(r:ℤ)*v i : ℤ) : ZMod (r*d))) = 0 := by
      simpa [torusDirection, zsmul_eq_mul, mul_assoc] using hc
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by omega)
    push_cast at hw
    linear_combination hw
  · rintro ⟨q,rfl⟩
    funext i
    have hz : (((d:ℤ)*q*(r:ℤ)*v i : ℤ) : ZMod (r*d)) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      refine ⟨q*v i, ?_⟩
      push_cast
      ring
    simpa [torusDirection, zsmul_eq_mul, mul_assoc] using hz

theorem order_torusDirection {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (v : Fin 3 → ℤ)
    (hp : Primitive v d) : addOrderOf (torusDirection r d v) = d := by
  apply (addOrderOf_eq_iff hd).mpr
  constructor
  · simpa using (torus_period hr v hp (d:ℤ)).mpr dvd_rfl
  · intro m hm hmpos he
    have he' : (m:ℤ) • torusDirection r d v = 0 := by simpa using he
    have hdiv := (torus_period hr v hp (m:ℤ)).mp he'
    have hle := Nat.le_of_dvd hmpos (Int.natCast_dvd_natCast.mp hdiv)
    omega

/-- Exact coset count, including d² for r=1 and 22³d² for r=22. -/
theorem torus_index {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (v : Fin 3 → ℤ)
    (hp : Primitive v d) : (AddSubgroup.zmultiples (torusDirection r d v)).index = r^3*d^2 := by
  classical
  letI : NeZero (r*d) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let H := AddSubgroup.zmultiples (torusDirection r d v)
  have hH : Nat.card H = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples, order_torusDirection hr hd v hp]
  have hG : Nat.card (Fin 3 → ZMod (r*d)) = (r*d)^3 := by
    rw [Nat.card_eq_fintype_card]
    simp [ZMod.card]
  have h := H.card_mul_index
  rw [hH, hG] at h
  apply Nat.eq_of_mul_eq_mul_left hd
  calc
    d * H.index = (r*d)^3 := h
    _ = d*(r^3*d^2) := by ring

/-- Coordinatewise reduction from the full ambient lattice. -/
def reduceTorus (N : ℕ) : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N) where
  toFun x := fun i => (x i : ZMod N)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem reduceTorus_surjective (N : ℕ) : Function.Surjective (reduceTorus N) := by
  intro w
  have hex (i : Fin 3) : ∃ z : ℤ, (z : ZMod N) = w i := ZMod.intCast_surjective _
  choose x hx using hex
  exact ⟨x, funext hx⟩

def scaledLattice (r d : ℕ) (v : Fin 3 → ℤ) : AddSubgroup (Fin 3 → ℤ) :=
  (AddSubgroup.zmultiples (torusDirection r d v)).comap (reduceTorus (r*d))

/-- This preimage is exactly r(dℤ³+ℤv), not merely a finite counting model. -/
theorem mem_scaledLattice {r d : ℕ} {v x : Fin 3 → ℤ} :
    x ∈ scaledLattice r d v ↔ ∃ t : ℤ, ∃ y : Fin 3 → ℤ,
      ∀ i, x i = (r:ℤ)*(t*v i + (d:ℤ)*y i) := by
  change reduceTorus (r*d) x ∈ AddSubgroup.zmultiples _ ↔ _
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hdiv (i : Fin 3) : (↑(r*d) : ℤ) ∣ x i - t*(r:ℤ)*v i := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      have h := congrFun ht i
      change t • torusDirection r d v i = (x i : ZMod (r*d)) at h
      simpa [torusDirection, zsmul_eq_mul, mul_assoc] using h
    choose y hy using hdiv
    refine ⟨t,y, fun i => ?_⟩
    have h := hy i
    push_cast at h
    linear_combination h
  · rintro ⟨t,y,hy⟩
    refine ⟨t, ?_⟩
    funext i
    have hh : (((t*(r:ℤ)*v i : ℤ) : ZMod (r*d))) = (x i : ZMod (r*d)) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      refine ⟨y i, ?_⟩
      rw [hy i]
      push_cast
      ring
    change t • torusDirection r d v i = (x i : ZMod (r*d))
    simpa [torusDirection, zsmul_eq_mul, mul_assoc] using hh

/-- Ambient lattice quotient index. -/
theorem scaledLattice_index {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (v : Fin 3 → ℤ)
    (hp : Primitive v d) : (scaledLattice r d v).index = r^3*d^2 := by
  rw [scaledLattice, AddSubgroup.index_comap_of_surjective _ (reduceTorus_surjective _)]
  exact torus_index hr hd v hp

end CoverFive.Geometry
