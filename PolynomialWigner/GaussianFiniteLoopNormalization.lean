import PolynomialWigner.GaussianScalarContractions
import PolynomialWigner.GaussianDiagonalProfile
import PolynomialWigner.GaussianScalarMean
import PolynomialWigner.ContractionNormalization
import PolynomialWigner.MicroscopicSpectralRealization
import PolynomialWigner.GaussianApproximateHierarchy

/-! The concrete GOE/GUE finite loop identity in microscopic eigenvalue
coordinates, with all covariance normalizations proved. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 1600000

theorem gaussian_spectralParameter (N : ℕ) (w : ℂ) : spectralParameter N 0 1 w=w/(N:ℂ) := by
  simp [spectralParameter]

theorem gaussian_spectralParameter_im {N : ℕ} (hN : 0<N) {w : ℂ} (hw : w.im≠0) :
    (w/(N:ℂ)).im≠0 := by
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simpa only [Complex.div_natCast_im] using div_ne_zero hw hn

def gaussianTraceData (N : ℕ) (hN : 0<N) (w : ℂ) (hw : w.im≠0) : SingleResolventTraceData 0 where
  z := w/(N:ℂ)
  hz := gaussian_spectralParameter_im hN hw
  B := distinguished 0
  scale := 1
  shift := 0

theorem gaussian_normalized_trace (β : Beta) {N : ℕ} (hN : 0<N)
    (ω : GaussianBulkSpace β) (w : ℂ) (hw : w.im≠0) :
    (N:ℂ)⁻¹*Matrix.trace (((gaussianBulkInput β).X N 0 ω-(w/(N:ℂ))•1)⁻¹)=
      microscopicResolvent (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) 0 w := by
  rw [trace_hermitian_resolvent _ ((gaussianBulkInput β).hermitian N 0 ω) _
    (gaussian_spectralParameter_im hN hw),sum_eigenvalues_of_charpoly _ _ _
      (gaussianBulkSpectrum_charpoly β N ω)
      (fun a : ℝ=>((a:ℂ)-w/(N:ℂ))⁻¹)]
  have hn := microscopic_normalization ((gaussianBulkSpectrum β).eigenvalue N ω)
    0 1 0 w (Nat.ne_of_gt hN) one_ne_zero
  simpa only [zero_div,Complex.ofReal_zero,Complex.ofReal_one,sub_zero,div_one,
    gaussian_spectralParameter,physicalStieltjes,scaledParticles] using hn.symm

theorem gaussianTraceData_value (β : Beta) {N : ℕ} (hN : 0<N)
    (ω : GaussianBulkSpace β) (w : ℂ) (hw : w.im≠0) :
    (gaussianTraceData N hN w hw).matrixValue gaussianLinearPencil
      (fun r=>(gaussianBulkInput β).X N r ω)=
      microscopicResolvent (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) 0 w := by
  rw [SingleResolventTraceData.matrixValue]
  dsimp only [gaussianTraceData]
  rw [one_mul,add_zero,gaussianLinearPencil_physicalResolvent_eq]
  have hJ : distinguished 0=(1:InternalMatrix 0) := by
    ext a b
    have ha : a=0 := Subsingleton.elim (α:=Fin 1) _ _
    have hb : b=0 := Subsingleton.elim (α:=Fin 1) _ _
    simp [distinguished,Matrix.one_apply,ha,hb]
  rw [hJ,Matrix.one_mul]
  change physicalScalarTrace (N:ℂ)⁻¹ (scalarPhysical _)=_
  rw [scalarPhysical_trace]
  exact gaussian_normalized_trace β hN ω w hw

theorem gaussian_interaction_normalization (β : Beta) {N : ℕ} (hN : 0<N)
    (ω : GaussianBulkSpace β) (w v : ℂ) (hw : w.im≠0) (hv : v.im≠0) :
    gaussianLinearPencil.scalarInteraction β 1
      (gaussianLinearPencil.physicalResolvent (w/(N:ℂ)) (fun r=>(gaussianBulkInput β).X N r ω))
      (gaussianLinearPencil.physicalResolvent (v/(N:ℂ)) (fun r=>(gaussianBulkInput β).X N r ω))=
    (2/β.value)*interaction (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) w v := by
  rw [gaussianLinearPencil_physicalResolvent_eq,gaussianLinearPencil_physicalResolvent_eq,
    gaussianLinearPencil_interaction_contraction,trace_hermitian_resolvent_product _
      ((gaussianBulkInput β).hermitian N 0 ω) _ _
      (gaussian_spectralParameter_im hN hw) (gaussian_spectralParameter_im hN hv),
    sum_eigenvalues_of_charpoly _ _ _ (gaussianBulkSpectrum_charpoly β N ω)
      (fun a : ℝ=>((a:ℂ)-w/(N:ℂ))⁻¹*((a:ℂ)-v/(N:ℂ))⁻¹^2)]
  simpa only [Complex.ofReal_one,one_pow,div_one,mul_one,one_mul,
    gaussian_spectralParameter,scaledParticles] using
      interaction_contraction_normalization β ((gaussianBulkSpectrum β).eigenvalue N ω)
        0 1 (Nat.ne_of_gt hN) one_ne_zero 1 w v

theorem gaussian_transpose_normalization (β : Beta) {N : ℕ} (hN : 0<N)
    (ω : GaussianBulkSpace β) (w : ℂ) (hw : w.im≠0) :
    ((2-β.value)/β.value)*gaussianLinearPencil.scalarTransposeContraction
      (gaussianLinearPencil.physicalResolvent (w/(N:ℂ)) (fun r=>(gaussianBulkInput β).X N r ω))=
    ((2-β.value)/β.value)*resolventDerivative
      (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) w := by
  cases β with
  | two=>norm_num [Beta.value]
  | one=>
    simp only [Beta.value,sub_self,zero_div,zero_mul,sub_zero,div_one]
    norm_num only [show (2:ℂ)-1=1 by norm_num,one_mul]
    have hT : ((gaussianBulkInput .one).X N 0 ω).transpose=(gaussianBulkInput .one).X N 0 ω :=
      matrix_transpose_eq_self_of_hermitian_real _ ((gaussianBulkInput .one).hermitian N 0 ω)
        (fun i j=>Complex.conj_eq_iff_im.mpr ((gaussianBulkInput .one).real_entries rfl N 0 ω i j))
    rw [gaussianLinearPencil_physicalResolvent_eq,gaussianLinearPencil_transpose_contraction,
      Matrix.transpose_nonsing_inv,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,hT,
      trace_hermitian_resolvent_square _ ((gaussianBulkInput .one).hermitian N 0 ω) _
        (gaussian_spectralParameter_im hN hw),
      sum_eigenvalues_of_charpoly _ _ _ (gaussianBulkSpectrum_charpoly .one N ω)
        (fun a : ℝ=>((a:ℂ)-w/(N:ℂ))⁻¹^2)]
    simpa only [Complex.ofReal_one,one_pow,div_one,mul_one,one_mul,
      gaussian_spectralParameter,scaledParticles] using
      transpose_contraction_normalization ((gaussianBulkSpectrum .one).eigenvalue N ω)
        0 1 (Nat.ne_of_gt hN) one_ne_zero 1 w

theorem gaussian_corrected_loop_eq (β : Beta) {N n : ℕ} (hN : 0<N)
    (ω : GaussianBulkSpace β) (w : ℂ) (hw : w.im≠0)
    (aux : Fin n → ℂ) (ha : ∀a,(aux a).im≠0) :
    (gaussianBulkInput β).correctedScalarLoopExpression gaussianLinearPencil (w/(N:ℂ)) 1
      (fun a=>gaussianTraceData N hN (aux a) (ha a)) (fun r=>(gaussianBulkInput β).X N r ω)=
    gaussianLoopIntegrand β (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) 0 w aux := by
  simp only [WignerInput.correctedScalarLoopExpression,
    gaussian_scalarLoopDiagonalExpression_zero β hN,add_zero,gaussianTraceData_value,
    scalarLoopExpression]
  have hI (a : Fin n) := gaussian_interaction_normalization β hN ω w (aux a) hw (ha a)
  change (_+_)*_+∑a,gaussianLinearPencil.scalarInteraction β 1
    (gaussianLinearPencil.physicalResolvent (w/(N:ℂ)) (fun r=>(gaussianBulkInput β).X N r ω))
    (gaussianLinearPencil.physicalResolvent (aux a/(N:ℂ)) (fun r=>(gaussianBulkInput β).X N r ω))*_=_
  simp_rw [hI]
  simp only [Nat.cast_zero,zero_add]
  rw [gaussian_transpose_normalization β hN ω w hw,gaussianLinearPencil_physicalResolvent_eq,
    gaussianLinearPencil_quadratic_contraction,gaussian_normalized_trace β hN ω w hw]
  simp only [gaussianLoopIntegrand,gaussianConfinement,loopIntegrand]
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  ring

theorem gaussian_finite_loop_identity (β : Beta) :
    GaussianFiniteLoopIdentity (gaussianBulkMeasure β) β
      (scaledParticles (gaussianBulkSpectrum β) 0 1) 0 := by
  intro N hN n w hw aux ha
  have h := gaussian_corrected_scalar_loop_mean_zero β hN (w/(N:ℂ)) 1
    (gaussian_spectralParameter_im hN hw) (fun a=>gaussianTraceData N hN (aux a) (ha a))
    (fun _=>rfl) (fun _=>by simp [gaussianTraceData])
  simpa only [gaussian_corrected_loop_eq β hN _ w hw aux ha] using h

end PolynomialWigner
