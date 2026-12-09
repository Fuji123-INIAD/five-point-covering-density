import CoverFive.R2PrimeCore
import CoverFive.FiniteMixedOrbit

namespace CoverFive.R2Prime

open Finite

/-- Every ordered physical preimage of every listed second ratio has a cover. -/
structure LiftPart (d k : ℕ) where
  labels : List ℕ
  sound : ∀ l ∈ labels, ∀ S ∈ physicalLifts d k l, PeriodicBound S.points

def checkedPart {d k : ℕ} (ls : List ℕ) {lookup : ℕ → Mask} {limit width : ℕ}
    (data : ℕ) (book : ∀ i<limit, (lookup i).Valid)
    (ok : checkBlock lookup limit width (ls.flatMap (physicalLifts d k)) data = true) :
    LiftPart d k :=
  ⟨ls, fun l hl S hS => block_sound book ok S (List.mem_flatMap.mpr ⟨l,hl,hS⟩)⟩

def joinLiftParts {d k : ℕ} (ps : List (LiftPart d k)) : LiftPart d k :=
  ⟨ps.flatMap LiftPart.labels, by
    intro l hl S hS
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hl
    exact p.sound l hp S hS⟩

/-- An independently supplied list in each ratio row is sufficient if the
remaining pairs have a geometric slope and every supplied lift has a cover. -/
theorem ofMixedChecks (d : ℕ) (hd : 0<d) (inv slope : ℕ → ℕ) (bad : List ℕ)
    (table : (k : ℕ) → LiftPart d k)
    (units : (List.range d).all (fun k => decide (k=0 ∨ (inv k*k)%d=1)) = true)
    (singles : (List.range d).all (fun k =>
      decide (k=0 ∨ k=1 ∨ k∈bad) || shortPass d 1 k (slope k)) = true)
    (pairs : bad.all (fun k => bad.all fun l =>
      decide (k=l) || shortPass d k l ((inv k * slope ((inv k*l)%d))%d) ||
      decide (l∈(table k).labels)) = true) : Bound d := by
  let raw := bad.flatMap fun k => (table k).labels.map fun l => (k,l)
  intro S he ha hab hbc hcd
  apply all_of_mixed_ratios d hd ?_ bad ?_ raw ?_ ?_ he ha hab hbc hcd
  · intro k hk hk'
    have z := List.all_eq_true.mp units k (List.mem_range.mpr hk')
    exact ⟨inv k,by simpa [Nat.ne_of_gt hk] using z⟩
  · intro k hk hk' hne
    have z := List.all_eq_true.mp singles k (List.mem_range.mpr hk')
    simp only [Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z with (hz|ho|hb)|hp
    · omega
    · contradiction
    · exact Or.inl hb
    · exact Or.inr (shortPass_sound hp)
  · intro k hk l hl hne
    have z := List.all_eq_true.mp (List.all_eq_true.mp pairs k hk) l hl
    simp only [Bool.or_eq_true,decide_eq_true_eq] at z
    rcases z with (hz|hp)|hr
    · contradiction
    · exact Or.inr (shortPass_sound hp)
    · exact Or.inl (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨l,hr,rfl⟩⟩)
  · intro k l h S hs
    obtain ⟨k',_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨l',hl',eq⟩ := List.mem_map.mp hm
    change (k',l')=(k,l) at eq
    cases eq
    exact (table _).sound _ hl' S hs

end CoverFive.R2Prime
