import CoverFive.GeometryFour
import Mathlib.Algebra.GCDMonoid.Finset

namespace CoverFive.Geometry

private def pack (a b : ℤ) : Fin 4 := ⟨((a%2)+2*(b%2)).toNat, by omega⟩
private def bitMask (m : Fin 3) (c : Fin 4) : ℕ :=
  if m=0 then c.val % 2 else if m=1 then c.val / 2 else (c.val+c.val/2)%2

/-- Counting the four color multiplicities suffices. Only individual label
identities (four possibilities) are evaluated by the kernel. -/
private theorem choose_mask (c : Fin 5→Fin 4)
    (hzero : ∃ i, c i=0) (hone : ∃ i, c i=1) (htwo : ∃ i, c i=2) :
    ∃ m : Fin 3, ∃ b : Fin 2, (Finset.univ.filter fun i => bitMask m (c i) = b.val).card=2 := by
  let n (a : Fin 4) := (Finset.univ.filter fun i => c i=a).card
  have pos (a : Fin 4) (h : ∃ i, c i=a) : 0<n a := by
    obtain ⟨i,hi⟩ := h
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have h₀ := pos _ hzero
  have h₁ := pos _ hone
  have h₂ := pos _ htwo
  have total : n 0+n 1+n 2+n 3=5 := by
    have single (a : Fin 4) : (if a=0 then 1 else 0)+(if a=1 then 1 else 0)+
        (if a=2 then 1 else 0)+(if a=3 then 1 else 0)=(1:ℕ) := by fin_cases a <;> decide
    have h := Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin 5))) rfl (fun i _ => single (c i))
    simpa only [n, Finset.card_filter, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  have count (m : Fin 3) (b : Fin 2) (u v : Fin 4)
      (hpair : ∀ a : Fin 4, (if bitMask m a = b.val then 1 else 0 : ℕ) =
        (if a=u then 1 else 0)+(if a=v then 1 else 0)) :
      (Finset.univ.filter fun i => bitMask m (c i) = b.val).card=n u+n v := by
    have h := Finset.sum_congr (s₁:=(Finset.univ : Finset (Fin 5))) rfl (fun i _ => hpair (c i))
    simpa only [n,Finset.card_filter,Finset.sum_add_distrib] using h
  have h : (n 0+n 2=2 ∨ n 1+n 3=2) ∨ (n 0+n 1=2 ∨ n 2+n 3=2) ∨
      (n 0+n 3=2 ∨ n 1+n 2=2) := by omega
  rcases h with (h|h)|(h|h)|(h|h)
  · exact ⟨0,0,(count 0 0 0 2 (by decide)).trans h⟩
  · exact ⟨0,1,(count 0 1 1 3 (by decide)).trans h⟩
  · exact ⟨1,0,(count 1 0 0 1 (by decide)).trans h⟩
  · exact ⟨1,1,(count 1 1 2 3 (by decide)).trans h⟩
  · exact ⟨2,0,(count 2 0 0 3 (by decide)).trans h⟩
  · exact ⟨2,1,(count 2 1 1 2 (by decide)).trans h⟩

private def select {α : Type*} [Add α] (m : Fin 3) (a b : α) : α :=
  if m = 0 then a else if m = 1 then b else a+b

private theorem mask_eq (m : Fin 3) (a b : ℤ) :
    bitMask m (pack a b) = ((select m a b)%2).toNat := by
  have bit (z : ℤ) : z%2=0 ∨ z%2=1 := by omega
  fin_cases m <;> rcases bit a with h|h <;> rcases bit b with h'|h' <;>
    simp [bitMask, pack, select, h, h'] <;> omega

def dot (L z : Plane) : ℤ := L.1*z.1+L.2*z.2

/-- A height on the normalized difference lattice whose parity separates
the five points into a pair and a triple. -/
theorem split_height (D : Fin 5 → Plane) (h0 : D 0 = 0)
    (hr : ∃ i j, det (D i) (D j) ≠ 0) :
    ∃ L : Plane, ∃ g : ℤ, g ≠ 0 ∧ ∃ h : Fin 5→ℤ, ∃ b : Fin 2,
      (∀ i, dot L (D i) = h i * g) ∧
      (Finset.univ.filter fun i => ((h i)%2).toNat = b.val).card = 2 := by
  classical
  let f (s : Fin 5 × Fin 5) := det (D s.1) (D s.2)
  let g := Finset.univ.gcd f
  have divs (i j : Fin 5) : g ∣ det (D i) (D j) :=
    Finset.gcd_dvd (f := f) (Finset.mem_univ (i,j))
  let k (i j : Fin 5) := det (D i) (D j) / g
  have hk (i j : Fin 5) : k i j * g = det (D i) (D j) := Int.ediv_mul_cancel (divs i j)
  have hg : g ≠ 0 := by
    intro hz
    obtain ⟨i,j,hij⟩ := hr
    have he := hk i j
    rw [hz,mul_zero] at he
    exact hij he.symm
  have hodd : ∃ i j, k i j % 2 = 1 := by
    by_contra! h
    have hdiv : 2*g ∣ g := by
      apply Finset.dvd_gcd
      rintro ⟨i,j⟩ _
      have he : k i j = 2*(k i j / 2) := by have := h i j; omega
      refine ⟨k i j / 2, ?_⟩
      change det (D i) (D j) = _
      linear_combination -(hk i j) + g*he
    obtain ⟨t,ht⟩ := hdiv
    have h1 : (1:ℤ) = 2*t := by apply mul_left_cancel₀ hg; linear_combination ht
    omega
  obtain ⟨u,v,huv⟩ := hodd
  have hdiag (i : Fin 5) : k i i = 0 := by simp [k,det,mul_comm]
  have hZl (i : Fin 5) : k 0 i = 0 := by simp [k,h0,det]
  have hZr (i : Fin 5) : k i 0 = 0 := by simp [k,h0,det]
  let c (i : Fin 5) := pack (k i v) (k u i)
  have c₀ : c 0 = 0 := by apply Fin.ext; simp [c,pack,hZl,hZr]
  have cu : c u = 1 := by apply Fin.ext; simp [c,pack,hdiag,huv]
  have cv : c v = 2 := by apply Fin.ext; simp [c,pack,hdiag,huv]
  obtain ⟨m,b,hm⟩ := choose_mask c ⟨0,c₀⟩ ⟨u,cu⟩ ⟨v,cv⟩
  let L : Plane := ((D v).2,-(D v).1)
  let M : Plane := (-(D u).2,(D u).1)
  let height (i : Fin 5) := select m (k i v) (k u i)
  refine ⟨select m L M,g,hg,height,b,?_,?_⟩
  · intro i
    have hL : dot L (D i) = k i v*g := by dsimp [dot,L]; rw [hk]; unfold det; ring
    have hM : dot M (D i) = k u i*g := by dsimp [dot,M]; rw [hk]; unfold det; ring
    by_cases hm0 : m=0
    · simpa only [height,select,if_pos hm0] using hL
    by_cases hm1 : m=1
    · simpa only [height,select,if_neg hm0,if_pos hm1] using hM
    simp only [height,select,if_neg hm0,if_neg hm1]
    change (L.1+M.1)*(D i).1+(L.2+M.2)*(D i).2=(k i v+k u i)*g
    unfold dot at hL hM
    linear_combination hL+hM
  · simpa only [c,mask_eq,height] using hm

end CoverFive.Geometry
