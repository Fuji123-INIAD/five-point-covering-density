import CoverFive.Finite
namespace CoverFive.R2Domain
open Finite
/-- Every mathematical representative at this diameter, including its reflection boundary. -/
def Bound (d : ℕ) : Prop := ∀ S : Shape, S.d=d →
    0<S.a → S.a<S.b → S.b<S.c → S.c<S.d →
    Nat.gcd (Nat.gcd (Nat.gcd S.a S.b) S.c) S.d=1 → S.a≤S.d-S.c → PeriodicBound S.points

structure Entry where
  d : ℕ
  bound : Bound d

theorem fromEntries (es : List Entry) {d : ℕ} (h : d∈es.map Entry.d) : Bound d := by
  obtain ⟨e,_,he⟩ := List.mem_map.mp h
  exact he ▸ e.bound

end CoverFive.R2Domain
