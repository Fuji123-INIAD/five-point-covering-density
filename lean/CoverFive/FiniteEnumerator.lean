import CoverFive.FiniteRows
import CoverFive.FiniteSieve

namespace CoverFive.Finite

def Shape.primitive (S : Shape) : Bool :=
  decide (Nat.gcd (Nat.gcd S.a S.b) (Nat.gcd S.c S.d) = 1)

/-- With d,c,b fixed, read the bit for a before visiting a candidate. The
whole d,c,b orientation and the weak endpoint-gap tie agree with T19. -/
def residualsAt (d : ℕ) (row : ℕ → ℕ → ℕ) : List Shape :=
  (List.range d).flatMap fun c => (List.range c).flatMap fun b =>
    if (row d c).testBit b then
      ((List.range (min b (d-c+1))).filter fun a =>
        decide (0<a) && (candidates row d b c).testBit a &&
        (row (d-a) (c-a)).testBit (b-a) && (Shape.mk a b c d).primitive).map
        fun a => ⟨a,b,c,d⟩
    else []

/-- Completeness, now for membership of the enumerator rather than an isolated
bit. Defined with arbitrary-width natural masks and ordered positive labels. -/
theorem mem_residualsAt {d : ℕ} {S : Shape} :
    S ∈ residualsAt d failedRow ↔ S.d=d ∧ 0<S.a ∧ S.a<S.b ∧ S.b<S.c ∧ S.c<d ∧
      S.a≤d-S.c ∧ S.primitive=true ∧ sieve S=false := by
  cases S with
  | mk a b c k =>
    unfold residualsAt
    simp only [List.mem_flatMap,List.mem_range]
    constructor
    · rintro ⟨z,hz,y,hy,hmem⟩
      split at hmem
      next ho =>
        obtain ⟨x,hx,he⟩ := List.mem_map.mp hmem
        simp only [Shape.mk.injEq] at he
        obtain ⟨e1,e2,e3,e4⟩ := he
        subst a
        subst b
        subst c
        subst k
        simp only [List.mem_filter,List.mem_range,lt_min_iff,Bool.and_eq_true,
          decide_eq_true_eq] at hx
        have hc : x<y := by tauto
        have hgap : x≤d-z := by omega
        have hrow : rowAdmits failedRow ⟨x,y,z,d⟩ = true := by
          simp only [rowAdmits,Bool.and_eq_true]; tauto
        exact ⟨rfl,by tauto,hc,hy,hz,hgap,by tauto,
          (actual_rowAdmits_iff (S:=⟨x,y,z,d⟩) hc hy hgap).mp hrow⟩
      next => simp at hmem
    · rintro ⟨he,ha,hab,hbc,hcd,hgap,hp,hs⟩
      change k=d at he
      subst k
      have hrow := (actual_rowAdmits_iff (S:=⟨a,b,c,d⟩) hab hbc hgap).mpr hs
      simp only [rowAdmits,Bool.and_eq_true] at hrow
      refine ⟨c,hcd,b,hbc,?_⟩
      have houter : (failedRow d c).testBit b=true := by tauto
      simp only [houter,if_true,List.mem_map,List.mem_filter,List.mem_range,
        lt_min_iff,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨a,⟨⟨hab,by omega⟩,?_⟩,rfl⟩
      tauto

/-- A complete kernel audit of all residuals of a diameter would suffice:
the analytically removed portion has already been discharged. -/
theorem diameter_of_residuals (d : ℕ)
    (remaining : ∀ S ∈ residualsAt d failedRow, PeriodicBound S.points)
    {S : Shape} (hd : S.d=d) (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c)
    (hcd : S.c<S.d) (hgap : S.a≤d-S.c) (hprim : S.primitive=true) : PeriodicBound S.points := by
  cases h : sieve S with
  | true => exact sieve_sound ha hab hbc hcd h
  | false => exact remaining S (mem_residualsAt.mpr ⟨hd,ha,hab,hbc,by omega,hgap,hprim,h⟩)

end CoverFive.Finite
