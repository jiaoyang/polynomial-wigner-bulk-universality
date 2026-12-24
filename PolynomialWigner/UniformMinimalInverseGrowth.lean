import PolynomialWigner.EntryEnvelopeL2
import PolynomialWigner.CanonicalSchurBounds
import PolynomialWigner.WignerPolynomialNorm
import PolynomialWigner.SchurHighImaginary

/-! Common polynomial bounds for the actual minimal inverse, with constants
chosen before both the matrix size and the spectral parameter. -/
noncomputable section
namespace PolynomialWigner
open scoped BigOperators
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
set_option maxHeartbeats 1000000

 theorem polynomialMinimalPencil_uniform_inverse_spectral_growth
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (a : ℕ) :
    ∃C : ℝ,0 ≤ C ∧ ∃m : ℕ,∀N : ℕ,0 < N→∀z : ℂ,z.im≠0→|(z.im)|⁻¹ ≤ (N:ℝ)^a→
      ∀x : EntryIndex k N → ℂ,∀i j : Fin (Fintype.card κ+1) × Fin N,
        ‖((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z (hermitianMatricesFromEntries x))⁻¹ i j‖ ≤
          C*scaledEntryEnvelope N x^m := by
  let PD := minimalSchurBackgroundPolynomial p b₀ hb hr B
  let PV := minimalSchurLiftPolynomial p b₀ hb hr B
  let CD := polynomialBlockL2Constant PD 1
  let CV := polynomialBlockL2Constant PV 1
  let mD := polynomialBlockDegree PD
  let mV := polynomialBlockDegree PV
  have hCD : 0 ≤ CD := polynomialBlockL2Constant_nonneg _ _
  have hCV : 0 ≤ CV := polynomialBlockL2Constant_nonneg _ _
  refine ⟨2*(CD+CV^2),by positivity,mD+2*mV+a,?_⟩
  intro N hN z hz hη x i j
  let R := scaledEntryEnvelope N x
  have hR : 1 ≤ R := scaledEntryEnvelope_one_le hN x
  have hR0 := zero_le_one.trans hR
  have hNR : (N:ℝ) ≤ R := natCast_le_scaledEntryEnvelope x
  have hcontrol := polynomialMinimalPencil_uniformSchurControl p hp b₀ hNil hb hr ho hs B R hR
  have hinput (r : Fin k) : L2ActionBound (hermitianMatricesFromEntries x r) R := by
    have hh := embeddedInput_l2ActionBound_entryEnvelope x (Function.Embedding.refl (Fin N)) r
    simpa only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id] using hh
  obtain ⟨S,hD,hV⟩ := hcontrol N hN (hermitianMatricesFromEntries x)
    (hermitianMatricesFromEntries_hermitian x) hinput
  have hD' : L2ActionBound S.D (CD*R^mD) :=
    hD.mono (polynomialBlockL2Constant_nonneg _ _) (polynomialBlockL2Constant_le_power PD hR)
  have hV' : L2ActionBound S.V (CV*R^mV) :=
    hV.mono (polynomialBlockL2Constant_nonneg _ _) (polynomialBlockL2Constant_le_power PV hR)
  have hg := l2ActionBound_hermitian_resolvent S.H S.hermitian_H z.re z.im hz
  rw [Complex.re_add_im] at hg
  have hg' : L2ActionBound (S.H-z • 1)⁻¹ (R^a) := hg.mono (by positivity)
    (hη.trans (pow_le_pow_left₀ (Nat.cast_nonneg N) hNR a))
  have hbound := hD'.add ((hV'.mul hg').mul (hV'.conjTranspose (by positivity)))
    (by positivity) (by positivity)
  rw [←S.inverse_eq z hz] at hbound
  apply (hbound.entry_norm_le (by positivity) i j).trans
  have hpow : (CV*R^mV*R^a)*(CV*R^mV)=CV^2*R^(2*mV+a) := by
    rw [pow_add,show 2*mV=mV+mV by omega,pow_add]
    ring
  rw [hpow]
  have hpD : R^mD ≤ R^(mD+2*mV+a) := pow_le_pow_right₀ hR (by omega)
  have hpV : R^(2*mV+a) ≤ R^(mD+2*mV+a) := pow_le_pow_right₀ hR (by omega)
  nlinarith [mul_le_mul_of_nonneg_left hpD hCD,mul_le_mul_of_nonneg_left hpV (sq_nonneg CV)]

end PolynomialWigner
