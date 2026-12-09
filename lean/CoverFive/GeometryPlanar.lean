import Mathlib.Tactic

namespace CoverFive.Geometry

abbrev Plane := ℤ × ℤ

def det (u v : Plane) : ℤ := u.1*v.2 - u.2*v.1

def HasPeriodicColors (A : Finset Plane) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ ∃ color : ℤ → ℤ → Fin 4,
    (∀ x y i j : ℤ, color (x+i*(Q:ℤ)) (y+j*(Q:ℤ)) = color x y) ∧
    (∀ b x y, ∃ p ∈ A, color (x-p.1) (y-p.2) = b)

private def bits (a b : ℤ) : Fin 4 :=
  ⟨(2*(a%2) + b%2).toNat, by omega⟩

private theorem output4 (a b c m n k : ℤ) (j : Fin 4) :
    bits a b = j ∨ bits (a-2*m) (b-1) = j ∨ bits (a-(2*k+1)) c = j ∨
    bits (a-(2*k+1)-2*n) (c-1) = j := by
  have bit (z : ℤ) : z%2=0 ∨ z%2=1 := by omega
  rcases bit a with h|h <;> rcases bit b with h'|h' <;> rcases bit c with h''|h'' <;>
    fin_cases j <;> simp only [bits, Fin.ext_iff] <;> omega

private def level (L : Plane) (g : ℤ) (x y : ℤ) : ℤ := (L.1*x+L.2*y)/g

private theorem level_sub (L u : Plane) {g m : ℤ} (hg : g ≠ 0)
    (h : L.1*u.1 + L.2*u.2 = m*g) (x y : ℤ) :
    level L g (x-u.1) (y-u.2) = level L g x y - m := by
  unfold level
  rw [show L.1*(x-u.1)+L.2*(y-u.2) = L.1*x+L.2*y-m*g by linear_combination -h]
  exact Int.sub_mul_ediv_right _ _ hg

private theorem level_period (L : Plane) {g Q : ℤ} (hg : g ≠ 0)
    (h : ∃ t : ℤ, Q = (2*t)*g) (x y i j : ℤ) :
    level L g (x+i*Q) (y+j*Q) % 2 = level L g x y % 2 := by
  obtain ⟨t,rfl⟩ := h
  unfold level
  rw [show L.1*(x+i*(2*t*g))+L.2*(y+j*(2*t*g)) =
      (L.1*x+L.2*y) + (2*((L.1*i+L.2*j)*t))*g by ring,
    Int.add_mul_ediv_right _ _ hg]
  omega

/-- Four offsets p, p+u, p+w and p+w+v have a periodic four-color covering
when u and v are independent and a height levels their endpoints into two
different parities. All floors are taken on the full ambient integer plane. -/
theorem colorable_of_pair (A : Finset Plane) (p u w v L : Plane) (g m n k : ℤ)
    (hp : p ∈ A) (hpu : p+u ∈ A) (hpw : p+w ∈ A) (hpwv : p+w+v ∈ A)
    (hD : det u v ≠ 0) (hg : g ≠ 0)
    (hu : L.1*u.1+L.2*u.2 = (2*m)*g) (hv : L.1*v.1+L.2*v.2 = (2*n)*g)
    (hw : L.1*w.1+L.2*w.2 = (2*k+1)*g) : HasPeriodicColors A := by
  let D := det u v
  let B : Plane := (v.2-u.2,u.1-v.1)
  have bu : B.1*u.1+B.2*u.2 = 1*D := by dsimp [B,D,det]; ring
  have bv : B.1*v.1+B.2*v.2 = 1*D := by dsimp [B,D,det]; ring
  let R := (2*g*D)^2
  have hR : 0 < R := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hg) hD)
  have hRg : ∃ t : ℤ, R = 2*t*g := ⟨2*g*D^2, by dsimp [R]; ring⟩
  have hRD : ∃ t : ℤ, R = 2*t*D := ⟨2*g^2*D, by dsimp [R]; ring⟩
  let color (x y : ℤ) := bits (level L g x y) (level B D x y)
  refine ⟨R.toNat, by omega, color, ?_, ?_⟩
  · intro x y i j
    have hq : (R.toNat : ℤ) = R := Int.toNat_of_nonneg hR.le
    rw [hq]
    apply Fin.ext
    dsimp only [color, bits]
    rw [level_period L hg hRg, level_period B hD hRD]
  · intro b X Y
    let x := X-p.1
    let y := Y-p.2
    let a := level L g x y
    let e := level B D x y
    let f := level B D (x-w.1) (y-w.2)
    have Eq1 : color (x-u.1) (y-u.2) = bits (a-2*m) (e-1) := by
      unfold color; rw [level_sub L u hg hu, level_sub B u hD bu]
    have Eq2 : color (x-w.1) (y-w.2) = bits (a-(2*k+1)) f := by
      unfold color; rw [level_sub L w hg hw]
    have Eq3 : color (x-w.1-v.1) (y-w.2-v.2) = bits (a-(2*k+1)-2*n) (f-1) := by
      unfold color; rw [level_sub L v hg hv, level_sub L w hg hw, level_sub B v hD bv]
    rcases output4 a e f m n k b with h|h|h|h
    · exact ⟨p,hp,h⟩
    · refine ⟨p+u,hpu, ?_⟩
      simpa only [x,y,Prod.fst_add,Prod.snd_add,sub_sub] using Eq1.trans h
    · refine ⟨p+w,hpw, ?_⟩
      simpa only [x,y,Prod.fst_add,Prod.snd_add,sub_sub] using Eq2.trans h
    · refine ⟨p+w+v,hpwv, ?_⟩
      simpa only [x,y,Prod.fst_add,Prod.snd_add,sub_sub,add_assoc] using Eq3.trans h

end CoverFive.Geometry
