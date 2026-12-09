import CoverFive.BJRBridge

/-! Exact BJR invariance under signed translations, reflection and dilation.
The dilation equality follows from independent residue classes at finite n. -/

namespace CoverFive.BJR

private theorem tau_translate_le {S : Finset ℤ} (hS : S.Nonempty) (u : ℤ) (n : ℕ) :
    tau (S.image (fun s => u+s)) n ≤ tau S n := by
  obtain ⟨A,hA,he⟩ := tau_attained hS n
  let B := A.image (fun t => t-u)
  have hB : CoversInterval (S.image (fun s => u+s)) B n := by
    intro x h₁ h₂
    obtain ⟨s,hs,ht⟩ := hA x h₁ h₂
    exact ⟨u+s, Finset.mem_image.mpr ⟨s,hs,rfl⟩, Finset.mem_image.mpr ⟨x-s,ht,by ring⟩⟩
  exact (tau_le hB).trans (he ▸ Finset.card_image_le)

theorem tau_translate {S : Finset ℤ} (hS : S.Nonempty) (u : ℤ) (n : ℕ) :
    tau (S.image (fun s => u+s)) n = tau S n := by
  apply le_antisymm (tau_translate_le hS u n)
  have hb := tau_translate_le (hS.image (fun s => u+s)) (-u) n
  have he : (fun s : ℤ => -u+s) ∘ (fun s => u+s) = id := by
    funext s
    change -u+(u+s)=s
    ring
  simpa only [Finset.image_image, he, Finset.image_id] using hb

private theorem tau_reflect_le {S : Finset ℤ} (hS : S.Nonempty) (n : ℕ) :
    tau (S.image (fun s => -s)) n ≤ tau S n := by
  obtain ⟨A,hA,he⟩ := tau_attained hS n
  let B := A.image (fun t => (n:ℤ)+1-t)
  have hB : CoversInterval (S.image (fun s => -s)) B n := by
    intro x h₁ h₂
    obtain ⟨s,hs,ht⟩ := hA ((n:ℤ)+1-x) (by omega) (by omega)
    refine ⟨-s, Finset.mem_image.mpr ⟨s,hs,rfl⟩, Finset.mem_image.mpr ⟨_,ht,?_⟩⟩
    ring
  exact (tau_le hB).trans (he ▸ Finset.card_image_le)

theorem tau_reflect {S : Finset ℤ} (hS : S.Nonempty) (n : ℕ) :
    tau (S.image (fun s => -s)) n = tau S n := by
  apply le_antisymm (tau_reflect_le hS n)
  have hb := tau_reflect_le (hS.image (fun s => -s)) n
  simpa [Finset.image_image] using hb

private def fiberIndex (g : ℕ) (z : ℤ) : ℕ := ((-z)%(g:ℤ)).toNat

private theorem mul_lower {S : Finset ℤ} (hS : S.Nonempty) {g : ℕ} (hg : 0<g) (n : ℕ) :
    g*tau S n ≤ tau (S.image (fun s => (g:ℤ)*s)) (g*n) := by
  have hgZ : 0 < (g:ℤ) := by exact_mod_cast hg
  obtain ⟨A,hA,he⟩ := tau_attained (hS.image (fun s => (g:ℤ)*s)) (g*n)
  let P (j : ℕ) := A.filter (fun z => fiberIndex g z = j)
  have hsum : A.card = ∑ j ∈ Finset.range g, (P j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x _
    apply Finset.mem_range.mpr
    dsimp [fiberIndex]
    have := Int.emod_lt_of_pos (-x) hgZ
    have := Int.emod_nonneg (-x) (ne_of_gt hgZ)
    omega
  have hpart (j : ℕ) (hj : j ∈ Finset.range g) : tau S n ≤ (P j).card := by
    have hjn := Finset.mem_range.mp hj
    have hjZ : (j:ℤ) < g := by exact_mod_cast hjn
    let B := (P j).image (fun z => (z+(j:ℤ))/(g:ℤ))
    have hb : CoversInterval S B n := by
      intro y h₁ h₂
      have hy0 := mul_le_mul_of_nonneg_left h₁ hgZ.le
      have hyn := mul_le_mul_of_nonneg_left h₂ hgZ.le
      obtain ⟨v,hv,ht⟩ := hA ((g:ℤ)*y-j) (by linarith) (by push_cast; linarith)
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hv
      let z := (g:ℤ)*y-j-(g:ℤ)*s
      have hmod : fiberIndex g z = j := by
        unfold fiberIndex
        rw [show -z = (j:ℤ) + (g:ℤ)*(s-y) by dsimp [z]; ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by positivity) hjZ]
        simp
      have hz : z ∈ P j := Finset.mem_filter.mpr ⟨ht,hmod⟩
      refine ⟨s,hs, Finset.mem_image.mpr ⟨z,hz,?_⟩⟩
      rw [show z+(j:ℤ) = (g:ℤ)*(y-s) by dsimp [z]; ring,
        Int.mul_ediv_cancel_left _ (ne_of_gt hgZ)]
    exact (tau_le hb).trans Finset.card_image_le
  rw [← he, hsum]
  calc
    _ = ∑ _j ∈ Finset.range g, tau S n := by simp
    _ ≤ _ := Finset.sum_le_sum hpart

private theorem mul_upper {S : Finset ℤ} (hS : S.Nonempty) {g : ℕ} (hg : 0<g) (n : ℕ) :
    tau (S.image (fun s => (g:ℤ)*s)) (g*n) ≤ g*tau S n := by
  have hgZ : 0 < (g:ℤ) := by exact_mod_cast hg
  obtain ⟨A,hA,he⟩ := tau_attained hS n
  let B := (A ×ˢ Finset.range g).image (fun p : ℤ × ℕ => (g:ℤ)*p.1-p.2)
  have hb : CoversInterval (S.image (fun s => (g:ℤ)*s)) B (g*n) := by
    intro x hx hn
    let y := (x-1)/(g:ℤ)+1
    let j := ((g:ℤ)-1-(x-1)%(g:ℤ)).toNat
    have hu := Int.emod_lt_of_pos (x-1) hgZ
    have hl := Int.emod_nonneg (x-1) (ne_of_gt hgZ)
    have hj : j < g := by dsimp [j]; omega
    have hjZ : (j:ℤ) = (g:ℤ)-1-(x-1)%(g:ℤ) := Int.toNat_of_nonneg (by omega)
    have hlow : 1≤y := by dsimp [y]; have := Int.ediv_nonneg (show 0≤x-1 by omega) hgZ.le; omega
    have hhigh : y≤n := by
      have hxn : x-1 < (n:ℤ)*g := by push_cast at hn; nlinarith
      have hdiv := Int.ediv_lt_of_lt_mul hgZ hxn
      dsimp [y]
      omega
    obtain ⟨s,hs,ht⟩ := hA y hlow hhigh
    have hxy : (g:ℤ)*y-j = x := by
      have hsplit := Int.emod_add_ediv (x-1) (g:ℤ)
      dsimp [y]
      rw [hjZ]
      linear_combination hsplit
    refine ⟨(g:ℤ)*s,Finset.mem_image.mpr ⟨s,hs,rfl⟩,?_⟩
    exact Finset.mem_image.mpr ⟨(y-s,j),Finset.mem_product.mpr
      ⟨ht, Finset.mem_range.mpr hj⟩, by dsimp; linear_combination hxy⟩
  calc
    _ ≤ B.card := tau_le hb
    _ ≤ (A ×ˢ Finset.range g).card := Finset.card_image_le
    _ = _ := by simp [he, Nat.mul_comm]

/-- Each of the g output residue classes requires exactly one copy of the
original finite-interval problem. -/
theorem tau_dilate_mul {S : Finset ℤ} (hS : S.Nonempty) {g : ℕ} (hg : 0<g) (n : ℕ) :
    tau (S.image (fun s => (g:ℤ)*s)) (g*n) = g*tau S n :=
  le_antisymm (mul_upper hS hg n) (mul_lower hS hg n)

theorem density_translate {S : Finset ℤ} (hS : S.Nonempty) (u : ℤ) :
    coveringDensity (S.image (fun s => u+s)) = coveringDensity S := by
  rw [coveringDensity_eq_finiteDensity (hS.image _), coveringDensity_eq_finiteDensity hS]
  simp only [finiteDensity, tau_translate hS]

theorem density_reflect {S : Finset ℤ} (hS : S.Nonempty) :
    coveringDensity (S.image (fun s => -s)) = coveringDensity S := by
  rw [coveringDensity_eq_finiteDensity (hS.image _), coveringDensity_eq_finiteDensity hS]
  simp [finiteDensity, tau_reflect hS]

theorem density_dilate {S : Finset ℤ} (hS : S.Nonempty) {g : ℕ} (hg : 0<g) :
    coveringDensity (S.image (fun s => (g:ℤ)*s)) = coveringDensity S := by
  have hm : Filter.Tendsto (fun n : ℕ => g*n) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro b
    refine Filter.eventually_atTop.mpr ⟨b, fun n hn => ?_⟩
    exact hn.trans (by simpa using (Nat.mul_le_mul_right n (show 1≤g by omega)))
  have hlim := (tau_tendsto_coveringDensity (hS.image (fun s => (g:ℤ)*s))).comp hm
  have hz : (g:ℝ) ≠ 0 := by exact_mod_cast (by omega : g≠0)
  have he (n : ℕ) : ((tau (S.image (fun s => (g:ℤ)*s)) (g*n):ℝ)/(g*n:ℕ)) = (tau S n:ℝ)/n := by
    rw [tau_dilate_mul hS hg]
    push_cast
    by_cases hn : n=0
    · simp [hn]
    · have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp <;> ring
  have h' : Filter.Tendsto (fun n : ℕ => (tau S n:ℝ)/n) Filter.atTop
      (nhds (coveringDensity (S.image (fun s => (g:ℤ)*s)))) := by
    simpa only [Function.comp_def, he] using hlim
  exact tendsto_nhds_unique h' (tau_tendsto_coveringDensity hS)

end CoverFive.BJR
