import CoverFive.Finite
import CoverFive.MaskKernel

namespace CoverFive.NativeSpec

open CoverFive.Finite

theorem covered_eq (w : Mask) (s : Shape) :
    MaskKernel.covered w.period w.bits s.a s.b s.c s.d = covered w s := rfl

theorem centerCount_eq (bits q : ℕ) :
    MaskKernel.centerCount bits q =
      ((Finset.range q).filter fun i => bits.testBit i = true).card := by
  induction q with
  | zero => simp [MaskKernel.centerCount]
  | succ q ih =>
    rw [MaskKernel.centerCount, ih, Finset.range_succ, Finset.filter_insert]
    split <;> simp_all

theorem valid_iff (w : Mask) : MaskKernel.valid w.period w.bits = true ↔ w.Valid := by
  simp only [MaskKernel.valid,decide_eq_true_eq,Mask.Valid,Mask.centers,centerCount_eq]

/-- Mathematical implication of accepting the two mask checks. The stand-alone
program's native execution is an additional replay, not a proof term for the
universal finite range or for the parsed contents of an external file. -/
theorem accepted_sound (w : Mask) (s : Shape)
    (hv : MaskKernel.valid w.period w.bits = true)
    (hc : MaskKernel.covered w.period w.bits s.a s.b s.c s.d = true) :
    CoverFive.PeriodicBound s.points :=
  covered_sound ((valid_iff w).mp hv) hc

end CoverFive.NativeSpec
