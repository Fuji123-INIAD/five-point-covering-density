import CoverFive.FiniteOrbit

namespace CoverFive.R2Prime

open Finite

/-- The source coordinate domain for one diameter. -/
def Bound (d : ℕ) : Prop := ∀ S : Shape, S.d=d →
    0<S.a → S.a<S.b → S.b<S.c → S.c<S.d → PeriodicBound S.points

/-- Store the theorem with its diameter, so that datum and proof cannot be decoupled. -/
structure Entry where
  diameter : ℕ
  bound : Bound diameter

theorem fromEntries (entries : List Entry) {S : Shape} (h : S.d ∈ entries.map Entry.diameter)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d) :
    PeriodicBound S.points := by
  obtain ⟨e,_,he⟩ := List.mem_map.mp h
  exact e.bound S he.symm ha hab hbc hcd

end CoverFive.R2Prime
