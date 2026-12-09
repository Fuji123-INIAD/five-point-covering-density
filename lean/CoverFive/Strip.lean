import CoverFive.Basic
import Mathlib.Combinatorics.Pigeonhole

/-! Discrete strip averaging by cuts and the four phases of an exact tiling.
A horizontal column contributes precisely d+M-m labels across all d cuts.
Counting the image of a fiber, rather than its multiplicity, allows collisions. -/
namespace CoverFive.Strip
open CoverFive

def remIndex {h : ℕ} (hp : 0 < h) (x : ℤ) : Fin h :=
  ⟨(x % (h : ℤ)).toNat, by
    have hz : (0 : ℤ) < h := by exact_mod_cast hp
    have := Int.emod_nonneg x hz.ne'
    have := Int.emod_lt_of_pos x hz
    omega⟩

theorem remIndex_val {h : ℕ} (hp : 0 < h) (x : ℤ) :
    ((remIndex hp x).val : ℤ) = x % (h : ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hp.ne')

/-- Unique lattice row in the half-open strip j ≤ dy-tx < j+d. -/
theorem strip_row {d : ℕ} (hd : 0 < d) (t x j : ℤ) :
    ∃! y : ℤ, j ≤ (d:ℤ)*y-t*x ∧ (d:ℤ)*y-t*x < j+d := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  let w := -j-t*x
  have h₀ := Int.emod_nonneg w hd'.ne'
  have h₁ := Int.emod_lt_of_pos w hd'
  have he := Int.emod_add_ediv w (d:ℤ)
  refine ⟨-(w/(d:ℤ)), ?_, ?_⟩
  · dsimp [w] at *; constructor <;> nlinarith
  · rintro y ⟨hy,hy'⟩
    have : (w+y*(d:ℤ))/(d:ℤ) = 0 := by
      apply Int.ediv_eq_zero_of_lt <;> dsimp [w] <;> nlinarith
    rw [Int.add_mul_ediv_right _ _ hd'.ne'] at this
    omega

/-- A phase is the unique offset of an exact periodic tiling; translating the
tile centers by that offset still covers the plane. -/
def PhaseCovers (A : Finset (ℤ × ℤ)) (color : ℤ → ℤ → Fin 4) : Prop :=
  ∀ b x y, ∃ p ∈ A, color (x-p.1) (y-p.2) = b

def SquarePeriod (Q : ℕ) (color : ℤ → ℤ → Fin 4) : Prop :=
  ∀ x y i j : ℤ, color (x+i*Q) (y+j*Q) = color x y

set_option maxHeartbeats 1200000 in
/-- Integer finite averaging with any rational cost budget. The actual expanded
strip has L=d+M-m slots in every column, including when it exceeds one period. -/
theorem project_ratio {A : Finset (ℤ × ℤ)} {d Q num den : ℕ}
    (hd : 0<d) (hQ : 0<Q) (hden : 0<den)
    {t m M : ℤ} (hm : m ≤ M) (hw : (den:ℤ)*((d:ℤ)+M-m) ≤ 4*(d:ℤ)*num)
    (hband : ∀ p ∈ A, m ≤ (d:ℤ)*p.2-t*p.1 ∧ (d:ℤ)*p.2-t*p.1 ≤ M)
    (color : ℤ → ℤ → Fin 4) (hc : PhaseCovers A color) (hp : SquarePeriod Q color) :
    ∃ C : Finset ℕ, C ⊆ Finset.range (d*Q) ∧ den*C.card ≤ num*(d*Q) ∧
      Covers (A.image Prod.fst) (periodSet (d*Q) C) := by
  classical
  let H := d*Q
  let L := ((d:ℤ)+M-m).toNat
  have hH : 0 < H := Nat.mul_pos hd hQ
  have hdZ : (0:ℤ)<d := by exact_mod_cast hd
  have hL : (L:ℤ) = (d:ℤ)+M-m := Int.toNat_of_nonneg (by omega)
  have hsize : den*L ≤ 4*d*num := by
    rw [←hL] at hw
    exact_mod_cast hw
  have hdenR : (0:ℚ)<den := by exact_mod_cast hden
  let label : Fin H × Fin L → Fin d × Fin 4 := fun v =>
    let u := M-t*(v.1.val:ℤ)-(v.2.val:ℤ)
    (remIndex hd u, color v.1.val (-(u/(d:ℤ))))
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hbudget : (Fintype.card (Fin H × Fin L) : ℚ) ≤
      Fintype.card (Fin d × Fin 4) • ((num:ℚ)*H/den) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, Nat.cast_ofNat]
    have hR : (den:ℚ)*L ≤ 4*d*num := by exact_mod_cast hsize
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hdenR).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hR (show (0:ℚ) ≤ H by positivity)]
  obtain ⟨b,hb⟩ := Fintype.exists_card_fiber_le_of_card_le_nsmul label hbudget
  let fiber := Finset.univ.filter (fun v => label v = b)
  let C := fiber.image (fun v : Fin H × Fin L => v.1.val)
  have hn : C.card ≤ fiber.card := Finset.card_image_le
  have hcost : den*C.card ≤ num*H := by
    have h₁ : (C.card:ℚ) ≤ fiber.card := by exact_mod_cast hn
    change (fiber.card:ℚ) ≤ (num:ℚ)*H/den at hb
    have hh := (le_div_iff₀ hdenR).mp (h₁.trans hb)
    exact_mod_cast (show (den:ℚ)*C.card ≤ num*H by linarith only [hh, mul_comm (den:ℚ) C.card])
  refine ⟨C,?_,hcost,?_⟩
  · intro r hr
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr v.1.isLt
  · intro x
    let j : ℤ := b.1.val
    have hj₀ : 0 ≤ j := by dsimp [j]; positivity
    have hj₁ : j < (d:ℤ) := by dsimp [j]; exact_mod_cast b.1.isLt
    obtain ⟨y,hy,_⟩ := strip_row hd t x j
    obtain ⟨p,hpA,hcol⟩ := hc b.2 x y
    obtain ⟨hmin,hmax⟩ := hband p hpA
    refine ⟨p.1,Finset.mem_image.mpr ⟨p,hpA,rfl⟩,?_⟩
    let z := x-p.1
    let s := y-p.2
    let k := (d:ℤ)*s-t*z-j+M
    have hk₀ : 0 ≤ k := by dsimp [k,s,z]; nlinarith [hy.1]
    have hk₁ : k < (L:ℤ) := by dsimp [k,s,z]; nlinarith [hy.2]
    let R := remIndex hH z
    let K : Fin L := ⟨k.toNat, by omega⟩
    have hK : (K.val:ℤ) = k := Int.toNat_of_nonneg hk₀
    let a := z/(H:ℤ)
    let s' := s-a*t*Q
    have hz : z = (R.val:ℤ) + a*(d:ℤ)*Q := by
      rw [remIndex_val]
      have he := Int.emod_add_ediv' z (H:ℤ)
      dsimp [H,a] at *
      push_cast at *
      nlinarith
    have hcol' : color R.val s' = b.2 := by
      have eq := hp (R.val:ℤ) s' (a*d) (a*t)
      rw [← hz, show s'+a*t*Q = s by dsimp [s']; ring] at eq
      exact eq.symm.trans hcol
    have hu : M-t*(R.val:ℤ)-(K.val:ℤ) = j + (-s')*(d:ℤ) := by
      rw [hK]
      dsimp [k,s']
      rw [hz]
      ring
    have hlabel : label (R,K) = b := by
      apply Prod.ext
      · apply Fin.ext
        change ((M-t*(R.val:ℤ)-(K.val:ℤ)) % (d:ℤ)).toNat = b.1.val
        rw [hu, Int.add_mul_emod_self, Int.emod_eq_of_lt hj₀ hj₁]
        exact Int.toNat_natCast _
      · change color R.val (-((M-t*(R.val:ℤ)-(K.val:ℤ))/(d:ℤ))) = b.2
        rw [hu, Int.add_mul_ediv_right _ _ hdZ.ne', Int.ediv_eq_zero_of_lt hj₀ hj₁]
        simpa using hcol'
    exact Finset.mem_image.mpr ⟨(R,K),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlabel⟩,rfl⟩

/-- A width at most d/11 after scaling gives the required 3/11 cover. -/
theorem project {A : Finset (ℤ × ℤ)} {d Q : ℕ} (hd : 0<d) (hQ : 0<Q)
    {t m M : ℤ} (hm : m ≤ M) (hw : 11*(M-m) ≤ (d:ℤ))
    (hband : ∀ p ∈ A, m ≤ (d:ℤ)*p.2-t*p.1 ∧ (d:ℤ)*p.2-t*p.1 ≤ M)
    (color : ℤ → ℤ → Fin 4) (hc : PhaseCovers A color) (hp : SquarePeriod Q color) :
    PeriodicBound (A.image Prod.fst) := by
  obtain ⟨C,hC,hsize,hcov⟩ := project_ratio (num:=3) (den:=11) hd hQ (by decide)
    hm (by push_cast; linarith) hband color hc hp
  exact ⟨d*Q,Nat.mul_pos hd hQ,C,hC,hsize,hcov⟩

end CoverFive.Strip
