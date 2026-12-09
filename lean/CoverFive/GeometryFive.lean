import CoverFive.GeometryParity

namespace CoverFive.Geometry

private theorem parallel_two (u v w : Plane) (hu : u ≠ 0)
    (hv : det u v = 0) (hw : det u w = 0) : det v w = 0 := by
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := by intro hy; apply hu; exact Prod.ext hx hy
    apply mul_left_cancel₀ hy
    unfold det at *
    linear_combination v.2*hw-w.2*hv
  · apply mul_left_cancel₀ hx
    unfold det at *
    linear_combination v.1*hw-w.1*hv

private theorem det_flip (u v : Plane) : det v u = -det u v := by unfold det; ring

private def four (P : Fin 5 → Plane) (i j k l : Fin 5) : Finset Plane :=
  {P i, P j, P k, P l}

private theorem finish (P : Fin 5 → Plane) (hi : Function.Injective P) (i j k l : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hc : HasPeriodicColors (four P i j k l)) :
    ∃ A ⊆ Finset.univ.image P, A.card = 4 ∧ HasPeriodicColors A := by
  refine ⟨four P i j k l, ?_, ?_, hc⟩
  · intro x hx
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · simp [four, Finset.card_insert_of_not_mem,hi.ne hij,hi.ne hik,hi.ne hil,
      hi.ne hjk,hi.ne hjl,hi.ne hkl]

private theorem triple_case (P : Fin 5 → Plane) (hi : Function.Injective P)
    {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcol : det (P b-P a) (P c-P a)=0) (hoff : det (P b-P a) (P d-P a) ≠ 0) :
    ∃ A ⊆ Finset.univ.image P, A.card = 4 ∧ HasPeriodicColors A := by
  have had : a ≠ d := by intro e; subst d; simp [det,mul_comm] at hoff
  have hbd : b ≠ d := by intro e; subst d; simp [det,mul_comm] at hoff
  have hcd : c ≠ d := by intro e; subst d; exact hoff hcol
  apply finish P hi a b c d hab hac had hbc hbd hcd
  let x := P b-P a
  let y := P c-P a
  let z := P d-P a
  have hyn : y ≠ 0 := sub_ne_zero.mpr (hi.ne hac.symm)
  have hdy : y-x ≠ 0 := by
    dsimp [y,x]
    simpa only [sub_left_inj,ne_eq,sub_eq_zero] using hi.ne hbc.symm
  have hxz : det x z ≠ 0 := hoff
  have hxy : det x y = 0 := hcol
  have hYZ : det y z ≠ 0 := by
    intro h
    apply hxz
    exact parallel_two y x z hyn (by simp only [det_flip x y,hxy,neg_zero]) h
  have hXdiff : det x (y-x)=0 := by dsimp [det] at hxy ⊢; linear_combination hxy
  have hDiff : det (y-x) z ≠ 0 := by
    intro h
    apply hxz
    exact parallel_two (y-x) x z hdy (by simp only [det_flip x (y-x),hXdiff,neg_zero]) h
  have eb : P a+x=P b := by dsimp [x]; abel
  have ec : P a+y=P c := by dsimp [y]; abel
  have ed : P a+z=P d := by dsimp [z]; abel
  apply four_nonparallel _ (P a) x y z (by simp [four]) (by rw [eb]; simp [four])
    (by rw [ec]; simp [four]) (by rw [ed]; simp [four])
  · intro he
    apply hxz
    dsimp [det] at he hxy ⊢; linear_combination he+hxy
  · intro he
    apply hYZ
    dsimp [det] at he hxy ⊢; linear_combination he-hxy
  · rw [det_flip (y-x) z]; omega

/-- Any five noncollinear integer points contain a periodically four-colorable
four-point subset. Pairwise distinctness and genuine affine rank are explicit. -/
theorem five_colors (P : Fin 5 → Plane) (hinj : Function.Injective P)
    (hrank : ∃ i j k, det (P j-P i) (P k-P i) ≠ 0) :
    ∃ A ⊆ Finset.univ.image P, A.card = 4 ∧ HasPeriodicColors A := by
  classical
  by_cases hcol : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ det (P b-P a) (P c-P a) = 0
  · obtain ⟨a,b,c,hab,hac,hbc,he⟩ := hcol
    have hex : ∃ d, det (P b-P a) (P d-P a) ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      have hall (d : Fin 5) : det (P b-P a) (P d-P a)=0 :=
        Classical.byContradiction (fun he => hn ⟨d,he⟩)
      obtain ⟨i,j,k,hne⟩ := hrank
      have trans (s t : Fin 5) : det (P b-P a) (P t-P s) = 0 := by
        have h₁ := hall t
        have h₂ := hall s
        dsimp [det] at h₁ h₂ ⊢
        linear_combination h₁-h₂
      exact hne (parallel_two _ _ _ (sub_ne_zero.mpr (hinj.ne hab.symm)) (trans i j) (trans i k))
    obtain ⟨d,hd⟩ := hex
    exact triple_case P hinj hab hac hbc he hd
  · let D (i : Fin 5) := P i-P 0
    have hr : ∃ i j, det (D i) (D j) ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      have hall (i j : Fin 5) : det (D i) (D j)=0 :=
        Classical.byContradiction (fun he => hn ⟨i,j,he⟩)
      obtain ⟨i,j,k,hne⟩ := hrank
      apply hne
      have h₁ := hall j k
      have h₂ := hall j i
      have h₃ := hall i k
      dsimp [D,det] at h₁ h₂ h₃ ⊢
      linear_combination h₁-h₂-h₃
    obtain ⟨L,g,hg,h,b,hL,hcard⟩ := split_height D (by simp [D]) hr
    let S := Finset.univ.filter (fun i => (h i%2).toNat = b.val)
    have hS : S.card=2 := hcard
    have hcS : Sᶜ.card=3 := by simp [Finset.card_compl,hS]
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (show 1<S.card by omega)
    obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst⟩ :=
      Finset.two_lt_card_iff.mp (show 2<Sᶜ.card by omega)
    have distinct {i j : Fin 5} (h₁ : i∈S) (h₂ : j∈Sᶜ) : i ≠ j := by
      rintro rfl
      exact (Finset.mem_compl.mp h₂) h₁
    have chooseV : det (P q-P p) (P s-P r) ≠ 0 ∨ det (P q-P p) (P t-P r) ≠ 0 := by
      by_contra! he
      exact hcol ⟨r,s,t,hrs,hrt,hst,parallel_two _ _ _
        (sub_ne_zero.mpr (hinj.ne hpq.symm)) he.1 he.2⟩
    obtain ⟨s,hs,hrs,hdet⟩ : ∃ u ∈ Sᶜ, r ≠ u ∧ det (P q-P p) (P u-P r) ≠ 0 := by
      rcases chooseV with h|h
      · exact ⟨s,hs,hrs,h⟩
      · exact ⟨t,ht,hrt,h⟩
    have eqBit {i : Fin 5} (hi : i∈S) : h i%2 = (b.val:ℤ) := by
      have e := (Finset.mem_filter.mp hi).2
      omega
    have oppBit {i : Fin 5} (hi : i∈Sᶜ) : h i%2 = 1-(b.val:ℤ) := by
      have ne : (h i%2).toNat ≠ b.val := by
        intro e
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      have := b.isLt
      omega
    have slope (i j : Fin 5) : dot L (P j-P i) = (h j-h i)*g := by
      have h₁ := hL j
      have h₂ := hL i
      dsimp [dot,D] at h₁ h₂ ⊢
      linear_combination h₁-h₂
    have de := eqBit hp
    have df := eqBit hq
    have dg := oppBit hr
    have dh := oppBit hs
    have eu : h q-h p = 2*((h q-h p)/2) := by omega
    have ev : h s-h r = 2*((h s-h r)/2) := by omega
    have ew : h r-h p = 2*((h r-h p)/2)+1 := by omega
    apply finish P hinj p q r s hpq (distinct hp hr) (distinct hp hs) (distinct hq hr) (distinct hq hs) hrs
    have eq1 : P p+(P q-P p)=P q := by abel
    have eq2 : P p+(P r-P p)=P r := by abel
    have eq3 : P p+(P r-P p)+(P s-P r)=P s := by abel
    apply colorable_of_pair _ (P p) (P q-P p) (P r-P p) (P s-P r) L g
      ((h q-h p)/2) ((h s-h r)/2) ((h r-h p)/2)
      (by simp [four]) (by rw [eq1]; simp [four]) (by rw [eq2]; simp [four]) (by rw [eq3]; simp [four]) hdet hg
    · exact (slope p q).trans (congrArg (fun a : ℤ => a*g) eu)
    · exact (slope r s).trans (congrArg (fun a : ℤ => a*g) ev)
    · exact (slope p r).trans (congrArg (fun a : ℤ => a*g) ew)

end CoverFive.Geometry
