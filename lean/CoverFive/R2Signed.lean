import CoverFive.R2CompositeMixed
import CoverFive.DiameterBound

namespace CoverFive.Finite.R2Composite

/-- The signed representative of the residue x of a slope product. -/
def centered (d x : ℕ) : ℤ :=
  let r := x % d
  if 2*r ≤ d then (r : ℤ) else (r : ℤ) - d

private def ordinate (d x : ℕ) : ℤ :=
  ((x / d : ℕ) : ℤ) + if 2*(x%d) ≤ d then 0 else 1

private theorem centered_eq (d x : ℕ) :
    centered d x = (x : ℤ) - (d : ℤ) * ordinate d x := by
  have H : ((x%d : ℕ) : ℤ) + (d:ℤ)*((x/d : ℕ):ℤ) = x := by
    exact_mod_cast Nat.mod_add_div x d
  by_cases h : 2*(x%d) ≤ d
  · simp only [centered, ordinate, if_pos h, add_zero]
    linear_combination H
  · simp only [centered, ordinate, if_neg h]
    linear_combination H

def signedShort (d a b c t : ℕ) : Bool :=
  let x := centered d (t*a)
  let y := centered d (t*b)
  let z := centered d (t*c)
  decide ((x≠0 ∨ y≠0 ∨ z≠0) ∧
    11*(max (max (max 0 x) y) z - min (min (min 0 x) y) z) ≤ (d:ℤ))

/-- One normalized slope certifies the full five-point lift even when
two residues coincide, or when they occur on opposite sides of zero. -/
theorem signedShort_sound {d a b c t : ℕ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hs : signedShort d a b c t=true) : PeriodicBound (fiveSet a b c d) := by
  let x := centered d (t*a)
  let y := centered d (t*b)
  let z := centered d (t*c)
  let v : Fin 3 → ℤ := ![(a:ℤ),(b:ℤ),(c:ℤ)]
  let Y : Fin 3 → ℤ := ![ordinate d (t*a), ordinate d (t*b), ordinate d (t*c)]
  let L := min (min (min 0 x) y) z
  let U := max (max (max 0 x) y) z
  have hh : (x≠0 ∨ y≠0 ∨ z≠0) ∧ 11*(U-L)≤(d:ℤ) := of_decide_eq_true hs
  have e (i : ℕ) : (t:ℤ)*i - (d:ℤ)*ordinate d (t*i) = centered d (t*i) := by
    simpa only [Nat.cast_mul] using (centered_eq d (t*i)).symm
  have hn : ∃ i, (t:ℤ)*v i-(d:ℤ)*Y i ≠ 0 := by
    rcases hh.1 with h|h|h
    · exact ⟨0,by change (t:ℤ)*a-(d:ℤ)*ordinate d (t*a)≠0; rwa [e]⟩
    · exact ⟨1,by change (t:ℤ)*b-(d:ℤ)*ordinate d (t*b)≠0; rwa [e]⟩
    · exact ⟨2,by change (t:ℤ)*c-(d:ℤ)*ordinate d (t*c)≠0; rwa [e]⟩
  have hr (i : Fin 4) : L ≤ Geometry.residual v d t Y i ∧ Geometry.residual v d t Y i ≤ U := by
    have bounds (s : ℤ) (h : s=0 ∨ s=x ∨ s=y ∨ s=z) : L≤s ∧ s≤U := by
      dsimp only [L,U]
      rcases h with rfl|rfl|rfl|rfl <;> omega
    fin_cases i
    · exact bounds 0 (Or.inl rfl)
    · change L ≤ (t:ℤ)*a - (d:ℤ)*ordinate d (t*a) ∧ (t:ℤ)*a - (d:ℤ)*ordinate d (t*a) ≤ U
      rw [e]; exact bounds x (Or.inr (Or.inl rfl))
    · change L ≤ (t:ℤ)*b - (d:ℤ)*ordinate d (t*b) ∧ (t:ℤ)*b - (d:ℤ)*ordinate d (t*b) ≤ U
      rw [e]; exact bounds y (Or.inr (Or.inr (Or.inl rfl)))
    · change L ≤ (t:ℤ)*c - (d:ℤ)*ordinate d (t*c) ∧ (t:ℤ)*c - (d:ℤ)*ordinate d (t*c) ≤ U
      rw [e]; exact bounds z (Or.inr (Or.inr (Or.inr rfl)))
  have extract : FiveLiftExtraction := by
    intro P hinj hnc
    obtain ⟨A,hsub,_,hcol⟩ := Geometry.five_colors P hinj hnc
    exact ⟨A,hsub,hcol⟩
  obtain ⟨w,⟨i,j,hw⟩,q,hq,C,hC,hsize,hcov⟩ := cover_of_lift extract ha hab hbc hcd hn
  change w = (Geometry.residual v d t Y i-Geometry.residual v d t Y j).toNat at hw
  have wd : 11*w≤d := by have := hr i; have := hr j; have := hh.2; omega
  refine ⟨q,hq,C,hC,?_,hcov⟩
  apply (Nat.mul_le_mul_left_iff (show 0<4*d by omega)).mp
  have h := Nat.mul_le_mul_right q wd
  have h' := Nat.mul_le_mul_left 11 hsize
  nlinarith only [h,h']

private theorem centered_scaled (d u t x : ℕ) :
    centered d (t*((u*x)%d)) = centered d ((t*u)*x) := by
  have h : t*((u*x)%d) ≡ (t*u)*x [MOD d] := by
    rw [Nat.mul_assoc]
    exact (Nat.mod_modEq (u*x) d).mul_left t
  unfold centered
  rw [show (t*((u*x)%d))%d=((t*u)*x)%d from h]

theorem signedShort_scaled (d u t a b c : ℕ) :
    signedShort d ((u*a)%d) ((u*b)%d) ((u*c)%d) t = signedShort d a b c (t*u) := by
  simp only [signedShort,centered_scaled]

theorem signedToPhysical (forward undo : ℕ → ℕ) {d g k l t : ℕ}
    (moves : Holds (fun a => decide (a=0 ∨ (RowTransport.mk (forward a) (undo a)).Valid d a)) 0 d)
    (hk : k<d) (hl : l<d) (hs : signedShort d g k l t=true) : Physical undo d g k l := by
  intro j _ _ admitted
  let S := liftShape undo d g k l j
  change Admitted g S at admitted
  obtain ⟨ha,hab,hbc,hcd,_,hG,_⟩ := admitted
  have hD : S.d=d := rfl
  have hmove := moves S.a (Nat.zero_le _) (by omega)
  have hr : (RowTransport.mk (forward S.a) (undo S.a)).Valid d S.a := by
    simpa only [decide_eq_true_eq, Nat.ne_of_gt ha, false_or] using hmove
  have H : forward S.a*undo S.a ≡ 1 [MOD d] := by rw [Nat.mul_comm]; exact hr.1
  have A : (forward S.a*S.a)%d=g := hr.2.trans hG
  have B : (forward S.a*S.b)%d=k := restore H hk
  have C : (forward S.a*S.c)%d=l := restore H hl
  apply signedShort_sound ha hab hbc hcd (t:=t*forward S.a)
  rw [hD,←signedShort_scaled d (forward S.a),A,B,C]
  exact hs

end CoverFive.Finite.R2Composite
