import PolynomialWigner.OrthogonalOneRatioFormula
import PolynomialWigner.HierarchyNoLinearPart

/-! The actual beta-one hierarchy has intensity dx/π and no linear drift. -/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem orthogonal_weightedMeanCountingMeasure_eq_cauchy
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν) :
    weightedMeanCountingMeasure ν=volume.withDensity (fun x=>ENNReal.ofReal (cauchyDensity x)) := by
  apply weightedMeanCountingMeasure_eq_cauchy_of_mean ν
  intro z hz
  simpa only [CMS.signValue_true,one_mul] using
    orthogonal_integral_anchoredNevanlinna_eq_sign ν hh ha he true hz

theorem orthogonal_meanCountingMeasure_eq_volume_div_pi
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν) : meanCountingMeasure ν=ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℝ) := by
  apply meanCountingMeasure_eq_volume_div_pi_of_mean ν
  intro z hz
  simpa only [CMS.signValue_true,one_mul] using
    orthogonal_integral_anchoredNevanlinna_eq_sign ν hh ha he true hz

theorem orthogonal_lintegral_count_eq_volume_div_pi
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻s,s.val.1.measure A ∂ν)=ENNReal.ofReal Real.pi⁻¹*volume A := by
  rw [←meanCountingMeasure_apply ν hA,orthogonal_meanCountingMeasure_eq_volume_div_pi ν hh ha he]
  rfl

theorem orthogonal_anchoredLinearCoefficient_eq_zero_ae
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν) :
    ∀ᵐs∂ν,anchoredLinearCoefficient s=0 := by
  obtain ⟨hai,hae⟩ := orthogonal_integral_anchoredNevanlinna_eq_sign ν hh ha he true
    (v := Complex.I) (by simp)
  simp only [anchoredNevanlinna_I,CMS.signValue_true,one_mul] at hai hae
  have hwi := integrable_nevanlinnaWeight_meanCountingMeasure ν hai.norm
  have hbind := integral_bind_real ν (fun s => s.val.1.measure)
    measurable_anchored_counting_measure nevanlinnaWeight continuous_nevanlinnaWeight.measurable
    hwi (fun s => s.integrable_weight)
  have hmass := congrArg (fun μ : Measure ℝ => μ Set.univ)
    (orthogonal_weightedMeanCountingMeasure_eq_cauchy ν hh ha he)
  dsimp only at hmass
  rw [weightedMeanCountingMeasure,withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ] at hmass
  simp only [Measure.restrict_univ] at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall nevanlinnaWeight_nonneg),
    ← ofReal_integral_eq_lintegral_ofReal integrable_cauchyDensity
      (Eventually.of_forall cauchyDensity_nonneg),integral_cauchyDensity,ENNReal.ofReal_one] at hmass
  have hw : (∫s,∫t,nevanlinnaWeight t ∂s.val.1.measure ∂ν)=1 := by
    rw [← hbind.2]
    exact ENNReal.ofReal_eq_one.mp hmass
  have haim : (∫s,s.val.2.im ∂ν)=1 := by
    simpa only [hae,Complex.I_im] using integral_im hai
  have hli : Integrable anchoredLinearCoefficient ν := hai.im.sub hbind.1
  apply (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall anchoredLinearCoefficient_nonneg) hli).mp
  change (∫s,s.val.2.im-(∫t,nevanlinnaWeight t ∂s.val.1.measure) ∂ν)=0
  have hiim : Integrable (fun s : AnchoredCountingState => s.val.2.im) ν := hai.im
  have hiw : Integrable (fun s : AnchoredCountingState => ∫t,nevanlinnaWeight t ∂s.val.1.measure) ν := hbind.1
  rw [integral_sub hiim hiw,haim,hw,sub_self]

/-- Therefore the actual upper-half-plane imaginary part is exactly the
Poisson transform of the counting state, with no additional drift. -/
theorem orthogonal_anchoredNevanlinna_im_eq_poisson_ae
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν) :
    ∀ᵐs∂ν,∀(c : ℝ),0<c → ∀x : ℝ,
      (anchoredNevanlinna s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)).im/Real.pi =
        ∫t,poissonKernel c (t-x) ∂s.val.1.measure := by
  filter_upwards [orthogonal_anchoredLinearCoefficient_eq_zero_ae ν hh ha he] with s hs
  intro c hc x
  have hz : (((x:ℂ)+(c⁻¹:ℝ)*Complex.I):ℂ).im≠0 := by simp [hc.ne']
  rw [anchoredNevanlinna_im_eq s hz,hs,mul_zero,zero_add,← integral_div]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  simpa using (poissonKernel_eq_resolvent_im hc x t).symm

end PolynomialWigner
