import CoverFive.GeometryPlanar
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

namespace CoverFive.Geometry

/-- At each target point the four distinct offsets realize every phase exactly once. -/
theorem unique_phase {A : Finset Plane} (hA : A.card=4) {color : ℤ → ℤ → Fin 4}
    (hc : ∀ b x y, ∃ p ∈ A, color (x-p.1) (y-p.2) = b) (x y : ℤ) (b : Fin 4) :
    ∃! p : A, color (x-p.val.1) (y-p.val.2) = b := by
  let F (p : A) := color (x-p.val.1) (y-p.val.2)
  have hs : Function.Surjective F := by
    intro j
    obtain ⟨p,hp,h⟩ := hc j x y
    exact ⟨⟨p,hp⟩,h⟩
  have card : Fintype.card A = Fintype.card (Fin 4) := by simpa using hA
  have hi := (Finite.injective_iff_surjective_of_equiv (f:=F) (Fintype.equivOfCardEq card)).mpr hs
  obtain ⟨p,hp⟩ := hs b
  exact ⟨p,hp,fun z hz => hi (hz.trans hp.symm)⟩

private theorem color_mod {Q : ℕ} {color : ℤ → ℤ → Fin 4}
    (hp : ∀ x y i j : ℤ, color (x+i*Q) (y+j*Q) = color x y)
    {x y u v : ℤ} (hx : (x : ZMod Q) = (u : ZMod Q)) (hy : (y : ZMod Q) = (v : ZMod Q)) :
    color x y = color u v := by
  obtain ⟨i,hi⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x u Q).mp hx
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y v Q).mp hy
  have hu : u = x+i*Q := by linarith [mul_comm i (Q:ℤ)]
  have hv : v = y+j*Q := by linarith [mul_comm j (Q:ℤ)]
  rw [hu,hv,hp]

abbrev Torus (Q : ℕ) := ZMod Q × ZMod Q

/-- Number of centers in a Q by Q square fundamental domain. The bijection
(offset, center) ↦ target simultaneously proves absence of overlaps. -/
theorem tile_quarter {A : Finset Plane} (hA : A.card = 4) {Q : ℕ} (hQ : 0<Q)
    {color : ℤ → ℤ → Fin 4}
    (hp : ∀ x y i j : ℤ, color (x+i*Q) (y+j*Q) = color x y)
    (hc : ∀ b x y, ∃ p ∈ A, color (x-p.1) (y-p.2) = b) (b : Fin 4) :
    letI : NeZero Q := ⟨hQ.ne'⟩
    4 * (Finset.univ.filter (fun z : Torus Q => color z.1.val z.2.val = b)).card = Q^2 := by
  classical
  letI : NeZero Q := ⟨hQ.ne'⟩
  let C := Finset.univ.filter (fun z : Torus Q => color z.1.val z.2.val = b)
  let off (p : A) : Torus Q := (p.val.1, p.val.2)
  let F (v : A × C) : Torus Q := off v.1 + v.2.val
  have castval (z : ZMod Q) : (((z.val : ℕ):ℤ):ZMod Q) = z := by simp
  have member (z : Torus Q) (p : A) :
      z-off p ∈ C ↔ color ((z.1.val:ℤ)-p.val.1) ((z.2.val:ℤ)-p.val.2) = b := by
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [color_mod hp (x:=((z-off p).1.val:ℤ)) (y:=((z-off p).2.val:ℤ))
      (u:=((z.1.val:ℤ)-p.val.1)) (v:=((z.2.val:ℤ)-p.val.2))
      (by simp [off,castval]) (by simp [off,castval])]
  have fibers (z : Torus Q) : ∃! p : A, z-off p ∈ C := by
    simp only [member]
    exact unique_phase hA hc _ _ b
  have hs : Function.Surjective F := by
    intro z
    obtain ⟨p,hp',_⟩ := fibers z
    exact ⟨(p,⟨z-off p,hp'⟩),by dsimp [F]; abel⟩
  have hi : Function.Injective F := by
    rintro ⟨p,v⟩ ⟨q,w⟩ he
    change off p + v.val = off q + w.val at he
    obtain ⟨u,_,hu⟩ := fibers (off p+v.val)
    have hp' : off p+v.val-off p ∈ C := by simpa only [add_sub_cancel_left] using v.property
    have hq' : off p+v.val-off q ∈ C := by rw [he]; simpa only [add_sub_cancel_left] using w.property
    have hpq := (hu p hp').trans (hu q hq').symm
    subst q
    have hvw : v=w := Subtype.ext (add_left_cancel he)
    subst w
    rfl
  have he := Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  simp only [Fintype.card_prod,Fintype.card_coe,hA,ZMod.card] at he
  simpa only [pow_two] using he

end CoverFive.Geometry
