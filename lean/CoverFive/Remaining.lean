import CoverFive.Frontier
import CoverFive.DiameterBound
import CoverFive.FiniteSmall
import CoverFive.Finite64
import CoverFive.FiniteEnumerator
import CoverFive.FiniteWindow
import CoverFive.FinitePrime389

namespace CoverFive

theorem periodic_of_rounded {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1) (hd : 2*d^2 < (d/11+1)^3) :
    PeriodicBound (fiveSet a b c d) := by
  obtain ⟨w,hw,q,hq,C,hC,hsize,hcov⟩ := cubic_certificate ha hab hbc hcd hg
  have hwd : w < d/11+1 := by
    by_contra! hh
    have hpow := Nat.pow_le_pow_left hh 3
    omega
  have h := Nat.mul_le_mul_right q (show 11*w≤d by omega)
  have hz := Nat.mul_le_mul_left 11 hsize
  refine ⟨q,hq,C,hC,?_,hcov⟩
  apply (Nat.mul_le_mul_left_iff (show 0<4*d by omega)).mp
  nlinarith only [h,hz]

/-- Exact mathematical obligation after applying the infinite theorem, the
rounded cubic test, the finite small band and the full diameter-64 replay. -/
def RemainingResiduals : Prop := ∀ S : Finite.Shape,
    0 < S.a → S.a < S.b → S.b < S.c → S.c < S.d →
    33 ≤ S.d → S.d ≤ 2650 → S.d ≠ 64 → S.d ≠ 389 → (S.d/11+1)^3 ≤ 2*S.d^2 →
    Nat.gcd (Nat.gcd (Nat.gcd S.a S.b) S.c) S.d = 1 → S.a ≤ S.d-S.c →
    Finite.sieve S = false → PeriodicBound S.points

theorem residualUpper_of_remaining (h : RemainingResiduals) : FiniteResidualUpper := by
  intro S ha hab hbc hcd hmax hg hgap hf
  by_cases low : S.d ≤ 24
  · exact Finite.small_all (by omega) low ha hab hbc hcd
  by_cases mid : S.d ≤ 32
  · apply Finite.window_all (by omega) mid ha hab hbc hcd hgap
    simp only [Finite.Shape.primitive,decide_eq_true_eq]
    simpa only [Nat.gcd_assoc] using hg
  by_cases eq64 : S.d = 64
  · exact Finite.all64 eq64 ha hab hbc hcd
  by_cases eq389 : S.d = 389
  · exact Finite.Prime389.full_diameter eq389 ha hab hbc hcd
  by_cases rounded : 2*S.d^2 < (S.d/11+1)^3
  · exact periodic_of_rounded ha hab hbc hcd hg rounded
  exact h S ha hab hbc hcd (by omega) hmax eq64 eq389 (by omega) hg hgap hf

theorem periodicUpper_of_remaining (h : RemainingResiduals) : UniversalPeriodicUpper :=
  periodicUpper_of_residuals (residualUpper_of_remaining h)

theorem maximum_of_remaining (h : RemainingResiduals) : FivePointMaximum :=
  maximum_of_periodicUpper (periodicUpper_of_remaining h)

/-- Numerical interface for future all-diameter replays. The list of physical
inputs is reconstructed by the formal enumerator before the identifiers are
consumed. Neither the host's residual count nor a checksum is a premise. -/
def RemainingCertificate : Prop := ∀ d : ℕ, 33≤d → d≤2650 → d≠64 → d≠389 → (d/11+1)^3 ≤ 2*d^2 →
  ∃ book : Array Finite.Mask, (∀ i : Fin book.size, (book[i.val]).Valid) ∧
    ∃ ids : List ℕ, Finite.checkRows book (Finite.residualsAt d Finite.failedRow) ids = true

theorem remaining_of_certificate (cert : RemainingCertificate) : RemainingResiduals := by
  intro S ha hab hbc hcd hlo hhi hd hd389 hround hprim hgap hfail
  obtain ⟨book,hbook,ids,ok⟩ := cert S.d hlo hhi hd hd389 hround
  have hp : S.primitive = true := by
    simp only [Finite.Shape.primitive,decide_eq_true_eq]
    simpa only [Nat.gcd_assoc] using hprim
  exact Finite.checkRows_sound book hbook ok S (Finite.mem_residualsAt.mpr
    ⟨rfl,ha,hab,hbc,hcd,hgap,hp,hfail⟩)

theorem periodicUpper_of_certificate (cert : RemainingCertificate) : UniversalPeriodicUpper :=
  periodicUpper_of_remaining (remaining_of_certificate cert)

theorem maximum_of_certificate (cert : RemainingCertificate) : FivePointMaximum :=
  maximum_of_periodicUpper (periodicUpper_of_certificate cert)

end CoverFive
