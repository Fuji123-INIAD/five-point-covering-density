import CoverFive.FiniteWindow25
import CoverFive.FiniteWindow29

namespace CoverFive.Finite

/-- The one surviving triangle in this fiber has (a,b)=(1,3). Reject a missing
row, a changed label, an extra encoded label and an out-of-range mask ID. -/
theorem window_format_controls :
    windowPieceGood 25 4 ⟨1,193,0⟩ = true ∧
    windowPieceGood 25 4 ⟨0,0,0⟩ = false ∧
    windowPieceGood 25 4 ⟨1,194,0⟩ = false ∧
    windowPieceGood 25 4 ⟨1,4289,0⟩ = false ∧
    windowPieceGood 25 4 ⟨1,193,511⟩ = false := by decide

/-- Complete periodic-density bound on the original normalized, primitive,
weak-reflection domain of all eight diameters. -/
theorem window_all {S : Shape} (hl : 25 ≤ S.d) (hu : S.d ≤ 32)
    (ha : 0<S.a) (hab : S.a<S.b) (hbc : S.b<S.c) (hcd : S.c<S.d)
    (hgap : S.a≤S.d-S.c) (hp : S.primitive=true) : PeriodicBound S.points := by
  refine diameter_of_residuals S.d ?_ rfl ha hab hbc hcd hgap hp
  generalize he : S.d = d at hl hu ⊢
  interval_cases d
  · exact window25_residual
  · exact window26_residual
  · exact window27_residual
  · exact window28_residual
  · exact window29_residual
  · exact window30_residual
  · exact window31_residual
  · exact window32_residual

end CoverFive.Finite
