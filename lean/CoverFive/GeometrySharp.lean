import CoverFive.GeometryIndex

namespace CoverFive.Geometry

/-- A single finite quotient pigeonhole lemma, with independent scaling,
box width, and diameter. In this version the quotient has its actual order
r³d², and no auxiliary period label is needed on the domain. -/
theorem short_lift_scaled {d r B : ℕ} (hd : 0<d) (hr : 0<r)
    (v : Fin 3 → ℤ) (hp : Primitive v d)
    (hc : r^3*d^2 < (B+1)^4-B^4) :
    ∃ t : ℤ, ∃ y : Fin 3→ℤ, (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, (r:ℤ)*(residual v d t y i - residual v d t y j) ≤ 2*(B:ℤ) := by
  classical
  let H := scaledLattice r d v
  have ix : H.index = r^3*d^2 := scaledLattice_index hr hd v hp
  letI : H.FiniteIndex := ⟨by rw [ix]; positivity⟩
  letI : Fintype ((Fin 3 → ℤ) ⧸ H) := Fintype.ofFinite _
  let f (p : Anchored B) : (Fin 3→ℤ) ⧸ H := (differences p : (Fin 3→ℤ) ⧸ H)
  have ncard : Fintype.card ((Fin 3→ℤ) ⧸ H) = H.index := by
    change _ = Nat.card _
    rw [Nat.card_eq_fintype_card]
  obtain ⟨p,q,hpq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [ncard,ix,card_anchored]; exact hc)
  have hmem : -differences p + differences q ∈ H := QuotientAddGroup.eq.mp he
  obtain ⟨t,z,hz⟩ := mem_scaledLattice.mp hmem
  let y (i : Fin 3) := -z i
  have hdiff (i : Fin 3) : differences q i - differences p i =
      (r:ℤ)*(t*v i - (d:ℤ)*y i) := by
    have h := hz i
    change -differences p i + differences q i = _ at h
    dsimp [y]
    linear_combination h
  refine ⟨t,y,?_,?_⟩
  · apply Classical.byContradiction
    intro hall
    apply hpq
    apply differences_injective
    funext i
    have he : t*v i-(d:ℤ)*y i = 0 := Classical.byContradiction (fun hn => hall ⟨i,hn⟩)
    have h := hdiff i
    rw [he, mul_zero] at h
    omega
  · let c (p : Anchored B) (i : Fin 4) : ℤ := (p.val i).val
    have hres (i : Fin 4) : (r:ℤ)*residual v d t y i =
        (c q i-c p i)-(c q 0-c p 0) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [residual]
      · have h := hdiff j
        change (c q j.succ-c q 0) - (c p j.succ-c p 0) = _ at h
        simp only [residual,Fin.cons_succ]
        linear_combination -h
    intro i j
    rw [mul_sub,hres,hres]
    have q₁ := (q.val i).isLt
    have q₂ := (q.val j).isLt
    have p₁ := (p.val i).isLt
    have p₂ := (p.val j).isLt
    dsimp [c]
    omega

/-- The exact anchored-box count already wins at d=2661. -/
theorem short_lift_2661 {d : ℕ} (hd : 2661≤d) (v : Fin 3→ℤ) (hp : Primitive v d) :
    ∃ t : ℤ, ∃ y : Fin 3→ℤ, (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, 11*(residual v d t y i - residual v d t y j) ≤ (d:ℤ) := by
  by_cases he : d=2661
  · subst d
    obtain ⟨t,y,hn,h⟩ := short_lift_scaled (r:=22) (B:=2661)
      (by decide : 0<2661) (by decide) v hp (by decide)
    exact ⟨t,y,hn,fun i j => by have := h i j; omega⟩
  · exact short_lift (by omega) v hp

private theorem scaled_count {d h n B : ℕ} (hh : 0<h) (hn : n=2*h^2)
    (hB : B+1=n*h) (hs : 2*d^2<h^3) : (2*n)^3*d^2 < (B+1)^4-B^4 := by
  have hp : (B+1)^4=B^4+(4*B^3+6*B^2+4*B+1) := by ring
  rw [hp,Nat.add_sub_cancel_left]
  zify at hn hB hh hs ⊢
  have hb : (B:ℤ)=(n:ℤ)*h-1 := by omega
  have nhpos : (1:ℤ) ≤ (n:ℤ)*h := by omega
  have key := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (h:ℤ)^3-2*(d:ℤ)^2 by omega)
    (show (0:ℤ) ≤ 4*(n:ℤ)^3 by positivity)
  have rem : 0 ≤ (4*(n:ℤ)-6*(h:ℤ)^2)*(n:ℤ)^2 := by
    rw [show 4*(n:ℤ)-6*(h:ℤ)^2=2*(h:ℤ)^2 by rw [hn]; ring]
    positivity
  rw [hb]
  nlinarith only [key,rem,nhpos]

/-- The full integer analogue of the closed convex-body estimate. A positive
residual gap cubed is at most 2d². In particular the largest gap, the width,
satisfies the estimate even at the limiting value. -/
theorem short_lift_cube {d : ℕ} (hd : 0<d) (v : Fin 3→ℤ) (hp : Primitive v d) :
    ∃ t : ℤ, ∃ y : Fin 3→ℤ, (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, (residual v d t y i - residual v d t y j).toNat^3 ≤ 2*d^2 := by
  have hex : ∃ h : ℕ, 2*d^2<h^3 :=
    ⟨2*d^2+1, by nlinarith [Nat.zero_le (d^6), Nat.zero_le (d^4)]⟩
  let h := Nat.find hex
  have hs : 2*d^2<h^3 := Nat.find_spec hex
  have hh : 0<h := Nat.pos_of_ne_zero (fun heq => by
    rw [heq] at hs
    exact (Nat.not_lt_zero _) hs)
  let n := 2*h^2
  have hn : 0<n := by dsimp [n]; positivity
  let B := n*h-1
  have hB : B+1=n*h := by dsimp [B]; have := Nat.mul_pos hn hh; omega
  obtain ⟨t,y,hnz,hw⟩ := short_lift_scaled hd (show 0<2*n by omega) v hp
    (scaled_count hh (rfl : n=2*h^2) hB hs)
  have upper : (h-1)^3 ≤ 2*d^2 := by
    apply Nat.le_of_not_gt
    exact Nat.find_min hex (show h-1<h by omega)
  refine ⟨t,y,hnz,fun i j => ?_⟩
  have hgap := hw i j
  push_cast at hgap
  have hbz : (B:ℤ)+1=(n:ℤ)*h := by exact_mod_cast hB
  have hlt : residual v d t y i - residual v d t y j < (h:ℤ) := by
    apply lt_of_not_ge
    intro he
    have key := mul_le_mul_of_nonneg_left he (show (0:ℤ) ≤ 2*(n:ℤ) by positivity)
    nlinarith only [key,hgap,hbz]
  have hnat : (residual v d t y i - residual v d t y j).toNat ≤ h-1 := by omega
  exact (Nat.pow_le_pow_left hnat 3).trans upper

/-- Rounding the cubic estimate before dividing by d certifies additional
diameters. This criterion is a pure integer test. -/
theorem short_lift_of_rounded_cube {d : ℕ} (hd : 0<d) (v : Fin 3→ℤ) (hp : Primitive v d)
    (hc : 2*d^2 < (d/11+1)^3) :
    ∃ t : ℤ, ∃ y : Fin 3→ℤ, (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, 11*(residual v d t y i - residual v d t y j) ≤ (d:ℤ) := by
  obtain ⟨t,y,hz,hw⟩ := short_lift_cube hd v hp
  refine ⟨t,y,hz,fun i j => ?_⟩
  let w := residual v d t y i - residual v d t y j
  have hpow : w.toNat^3 ≤ 2*d^2 := hw i j
  have hle : w.toNat ≤ d/11 := by
    apply Nat.le_of_not_gt
    intro hg
    have := Nat.pow_le_pow_left (show d/11+1 ≤ w.toNat by omega) 3
    omega
  change 11*w ≤ (d:ℤ)
  omega

/-- Uniform analytic threshold 2651. The rounded cubic test also accepts
2629 and 2640 through 2645. -/
theorem short_lift_2651 {d : ℕ} (hd : 2651≤d) (v : Fin 3→ℤ) (hp : Primitive v d) :
    ∃ t : ℤ, ∃ y : Fin 3→ℤ, (∃ i, t*v i - (d:ℤ)*y i ≠ 0) ∧
      ∀ i j, 11*(residual v d t y i - residual v d t y j) ≤ (d:ℤ) := by
  by_cases he : 2662 ≤ d
  · exact short_lift he v hp
  · apply short_lift_of_rounded_cube (by omega) v hp
    have hu : d ≤ 2661 := by omega
    have hquot : d/11=241 := by omega
    calc
      2*d^2 ≤ 2*2661^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ < _ := by rw [hquot]; decide

theorem rounded_low_cases {d : ℕ} (hc : d=2629 ∨ (2640≤d ∧ d≤2645)) :
    2*d^2 < (d/11+1)^3 := by
  rcases hc with rfl|⟨h₁,h₂⟩
  · decide
  · interval_cases d <;> decide

end CoverFive.Geometry
