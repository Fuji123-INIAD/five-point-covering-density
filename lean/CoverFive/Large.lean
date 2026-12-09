import CoverFive.GeometrySharp
import CoverFive.GeometryPlanar
import CoverFive.Strip
import CoverFive.NormalForm

namespace CoverFive
open Geometry
abbrev FiveLiftExtraction := ∀ P : Fin 5 → Plane, Function.Injective P →
  (∃ i j k, det (P j-P i) (P k-P i) ≠ 0) →
  ∃ A : Finset Plane, A ⊆ Finset.univ.image P ∧ HasPeriodicColors A

/-- Projection at the actual integral width w. The two endpoint residuals are
zero, so a nonzero interior residual supplies a noncollinearity witness. -/
theorem cover_of_lift (extract : FiveLiftExtraction) {a b c d : ℕ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    {t : ℤ} {y : Fin 3 → ℤ}
    (hn : ∃ i, t*(![(a:ℤ),(b:ℤ),(c:ℤ)] i) - (d:ℤ)*y i ≠ 0) :
    ∃ w : ℕ, (∃ i j, w = (Geometry.residual ![(a:ℤ),(b:ℤ),(c:ℤ)] d t y i -
        Geometry.residual ![(a:ℤ),(b:ℤ),(c:ℤ)] d t y j).toNat) ∧
      ∃ q : ℕ, 0<q ∧ ∃ C : Finset ℕ, C ⊆ Finset.range q ∧
        (4*d)*C.card ≤ (d+w)*q ∧ Covers (fiveSet a b c d) (periodSet q C) := by
  classical
  let v : Fin 3 → ℤ := ![(a:ℤ), (b:ℤ), (c:ℤ)]
  obtain ⟨i,hi⟩ := hn
  change t*v i-(d:ℤ)*y i ≠ 0 at hi
  let P : Fin 5 → Plane := ![(0,0),((d:ℤ),t),((a:ℤ),y 0),((b:ℤ),y 1),((c:ℤ),y 2)]
  have hinj : Function.Injective P := by
    intro j k hjk
    have he := congrArg Prod.fst hjk
    fin_cases j <;> fin_cases k <;> simp [P] at * <;> omega
  have hnc : ∃ j k l, det (P k-P j) (P l-P j) ≠ 0 := by
    fin_cases i
    · refine ⟨0,1,2,?_⟩
      simpa [P,v,det,mul_comm,sub_ne_zero] using (Ne.symm (sub_ne_zero.mp hi))
    · refine ⟨0,1,3,?_⟩
      simpa [P,v,det,mul_comm,sub_ne_zero] using (Ne.symm (sub_ne_zero.mp hi))
    · refine ⟨0,1,4,?_⟩
      simpa [P,v,det,mul_comm,sub_ne_zero] using (Ne.symm (sub_ne_zero.mp hi))
  obtain ⟨A,hA,Q,hQ,col,hper,hcol⟩ := extract P hinj hnc
  let f (j : Fin 5) := (d:ℤ)*(P j).2-t*(P j).1
  have rep (j : Fin 5) : ∃ k, f j = -Geometry.residual v d t y k := by
    fin_cases j
    · exact ⟨0, by simp [f,P,Geometry.residual]⟩
    · exact ⟨0, by simp [f,P,Geometry.residual,mul_comm]⟩
    · refine ⟨1, ?_⟩
      change (d:ℤ)*y 0-t*a = -(t*a-(d:ℤ)*y 0)
      ring
    · refine ⟨2, ?_⟩
      change (d:ℤ)*y 1-t*b = -(t*b-(d:ℤ)*y 1)
      ring
    · refine ⟨3, ?_⟩
      change (d:ℤ)*y 2-t*c = -(t*c-(d:ℤ)*y 2)
      ring
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 5)) f Finset.univ_nonempty
  obtain ⟨hi',_,hhi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5)) f Finset.univ_nonempty
  obtain ⟨l,hl⟩ := rep lo
  obtain ⟨u,hu⟩ := rep hi'
  let w := (f hi'-f lo).toNat
  have hw₀ : 0 ≤ f hi'-f lo := sub_nonneg.mpr (hlo _ (Finset.mem_univ _))
  have hw : (w:ℤ)= f hi'-f lo := Int.toNat_of_nonneg hw₀
  have hs : w = (Geometry.residual v d t y l-Geometry.residual v d t y u).toNat := by
    dsimp [w]
    rw [hl,hu]
    congr 1
    ring
  obtain ⟨C,hC,hcost,cov⟩ := Strip.project_ratio (d:=d) (Q:=Q) (t:=t) (m:=f lo) (M:=f hi')
    (num:=d+w) (den:=4*d) (by omega) hQ (by omega) (hlo _ (Finset.mem_univ _))
    (by push_cast; rw [hw]; nlinarith) (A:=A) (by
      intro p hp
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hA hp)
      exact ⟨hlo j (Finset.mem_univ _),hhi j (Finset.mem_univ _)⟩) col hcol hper
  refine ⟨w,⟨l,u,hs⟩,d*Q,Nat.mul_pos (by omega) hQ,C,hC,hcost,?_⟩
  intro x
  obtain ⟨s,hs,hc⟩ := cov x
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hA hp)
  refine ⟨(P j).1, ?_, hc⟩
  fin_cases j <;> simp [P,fiveSet]

theorem large_of_extraction (extract : FiveLiftExtraction) {a b c d : ℕ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : 2651≤d)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) : PeriodicBound (fiveSet a b c d) := by
  let v : Fin 3 → ℤ := ![(a:ℤ), (b:ℤ), (c:ℤ)]
  obtain ⟨t,y,hn,hw⟩ := short_lift_2651 hd v (primitive_of_gcd hg)
  obtain ⟨w,⟨i,j,hw'⟩,q,hq,C,hC,hsize,hcover⟩ := cover_of_lift extract ha hab hbc hcd hn
  have hj := hw i j
  change w = (Geometry.residual v d t y i - Geometry.residual v d t y j).toNat at hw'
  have hb : 11*w ≤ d := by omega
  refine ⟨q,hq,C,hC,?_,hcover⟩
  have h := Nat.mul_le_mul_right q hb
  have hz := Nat.mul_le_mul_left 11 hsize
  apply (Nat.mul_le_mul_left_iff (show 0<4*d by omega)).mp
  nlinarith only [h,hz]
  
end CoverFive
