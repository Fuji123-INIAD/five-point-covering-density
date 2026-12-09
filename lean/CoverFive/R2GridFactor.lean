import CoverFive.R2SeedGrid

namespace CoverFive.Finite.R2Composite

private theorem grid_from_nonprimitive {d g : ℕ} {u : ℕ → ℕ} {xs ys : List ℕ}
    (h : ∀ k∈xs, ∀ l∈ys, content g k l d ≠ 1) : Grid u d g xs ys := by
  intro k hk l hl
  refine Or.inl ⟨0,?_⟩
  simp only [pairTest,Bool.or_eq_true,decide_eq_true_eq]
  exact Or.inr (Or.inr (h k hk l hl))

private theorem content_ne_one_of_factor {p d g k l : ℕ} (hp : 1 < p)
    (hg : p ∣ g) (hk : p ∣ k) (hl : p ∣ l) (hd : p ∣ d) : content g k l d ≠ 1 := by
  have h : p ∣ content g k l d := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd hg hk) hl) hd
  intro hc
  rw [hc] at h
  have := Nat.le_of_dvd (by decide : 0<1) h
  omega

/-- An entire rectangle of a normalized gcd-class contains only nonprimitive
inputs when a common nontrivial factor divides its two coordinate labels. -/
theorem grid_of_common_factor {d g : ℕ} {u : ℕ → ℕ} {xs ys : List ℕ} (p : ℕ)
    (hp : 1 < p) (hg : p ∣ g) (hd : p ∣ d)
    (hx : xs.all (fun k => decide (p ∣ k)) = true)
    (hy : ys.all (fun l => decide (p ∣ l)) = true) : Grid u d g xs ys := by
  apply grid_from_nonprimitive
  intro k hk l hl
  exact content_ne_one_of_factor hp hg (of_decide_eq_true (List.all_eq_true.mp hx k hk))
    (of_decide_eq_true (List.all_eq_true.mp hy l hl)) hd

/-- For a full gcd-class all cells can be discharged by a small list of gcd
values. Different pairs of values may require different common factors. -/
theorem grid_of_factor_classes {d g : ℕ} {u : ℕ → ℕ} {xs : List ℕ} (es : List ℕ)
    (hg : g ∣ d) (xe : xs.all (fun k => decide (Nat.gcd g k ∈ es))=true)
    (pe : es.all (fun a => es.all fun b => decide (1 < Nat.gcd a b))=true) :
    Grid u d g xs xs := by
  apply grid_from_nonprimitive
  intro k hk l hl
  have ek := of_decide_eq_true (List.all_eq_true.mp xe k hk)
  have el := of_decide_eq_true (List.all_eq_true.mp xe l hl)
  have hb := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pe _ ek) _ el)
  let p := Nat.gcd (Nat.gcd g k) (Nat.gcd g l)
  have pk : p ∣ Nat.gcd g k := Nat.gcd_dvd_left _ _
  have pl : p ∣ Nat.gcd g l := Nat.gcd_dvd_right _ _
  have pg : p ∣ g := pk.trans (Nat.gcd_dvd_left _ _)
  exact content_ne_one_of_factor hb pg (pk.trans (Nat.gcd_dvd_right _ _))
    (pl.trans (Nat.gcd_dvd_right _ _)) (pg.trans hg)

end CoverFive.Finite.R2Composite
