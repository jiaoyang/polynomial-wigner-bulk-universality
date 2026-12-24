import PolynomialWigner.IntegralBind
import PolynomialWigner.OneRatioFormula

/-! The actual intensity measure obtained by integrating the counting state.
Its weighted version is finite, and its Stieltjes transform is computed directly
from the reconstructed anchor identity and the proved mean resolvent formula. -/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

lemma measurable_anchored_counting_measure :
    Measurable (fun s : AnchoredCountingState => s.val.1.measure) :=
  LocalCountingMeasure.measurable_measure.comp (measurable_fst.comp measurable_subtype_coe)

def meanCountingMeasure (ν : Measure AnchoredCountingState) : Measure ℝ :=
  ν.bind (fun s => s.val.1.measure)

theorem meanCountingMeasure_apply (ν : Measure AnchoredCountingState)
    {A : Set ℝ} (hA : MeasurableSet A) :
    meanCountingMeasure ν A = ∫⁻ s,s.val.1.measure A ∂ν :=
  Measure.bind_apply hA measurable_anchored_counting_measure.aemeasurable

lemma integrable_nevanlinnaWeight_meanCountingMeasure
    (ν : Measure AnchoredCountingState)
    (hi : Integrable (fun s : AnchoredCountingState => ‖s.val.2‖) ν) :
    Integrable nevanlinnaWeight (meanCountingMeasure ν) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    continuous_nevanlinnaWeight.aestronglyMeasurable
    (Eventually.of_forall nevanlinnaWeight_nonneg)).mp
  apply ne_of_lt
  rw [meanCountingMeasure,Measure.lintegral_bind measurable_anchored_counting_measure.aemeasurable
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal.aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono (fun s => ?_)) hi.lintegral_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal s.integrable_weight
    (Eventually.of_forall nevanlinnaWeight_nonneg)]
  exact ENNReal.ofReal_le_ofReal (s.integral_weight_le_im.trans (Complex.im_le_norm _))

def weightedMeanCountingMeasure (ν : Measure AnchoredCountingState) : Measure ℝ :=
  (meanCountingMeasure ν).withDensity (fun x => ENNReal.ofReal (nevanlinnaWeight x))

lemma isFiniteMeasure_weightedMeanCountingMeasure (ν : Measure AnchoredCountingState)
    (hi : Integrable (fun s : AnchoredCountingState => ‖s.val.2‖) ν) :
    IsFiniteMeasure (weightedMeanCountingMeasure ν) :=
  isFiniteMeasure_withDensity (integrable_nevanlinnaWeight_meanCountingMeasure ν hi).lintegral_lt_top.ne

lemma integral_weightedMeanCountingMeasure_resolvent (ν : Measure AnchoredCountingState) (z : ℂ) :
    (∫ x,((x:ℂ)-z)⁻¹ ∂weightedMeanCountingMeasure ν) =
      ∫ x,anchoredResolventKernel z x ∂meanCountingMeasure ν := by
  rw [weightedMeanCountingMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg x),Complex.real_smul]
    rfl)

/-- Except at the removable point `i`, the finite weighted intensity has the
literal Cauchy transform. The point is removed by continuity in the next file. -/
theorem weightedMeanCountingMeasure_stieltjes_of_ne_I
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    {z : ℂ} (hz : 0<z.im) (hzi : z≠Complex.I) :
    (∫ x,((x:ℂ)-z)⁻¹ ∂weightedMeanCountingMeasure ν) = -(z+Complex.I)⁻¹ := by
  obtain ⟨hanchor,hmean⟩ := integral_anchoredNevanlinna_eq_sign ν hh ha he true (v := Complex.I) (by simp)
  simp only [anchoredNevanlinna_I,CMS.signValue_true,one_mul] at hanchor hmean
  obtain ⟨hzint,hzmean⟩ := integral_anchoredNevanlinna_eq_sign ν hh ha he true hz
  simp only [CMS.signValue_true,one_mul] at hzmean
  have hweight := integrable_nevanlinnaWeight_meanCountingMeasure ν hanchor.norm
  have hk := integral_bind_complex ν (fun s => s.val.1.measure)
    measurable_anchored_counting_measure (anchoredResolventKernel z)
    (continuous_anchoredResolventKernel hz.ne').measurable
    (integrable_anchoredResolventKernel _ hweight hz.ne')
    (fun s => integrable_anchoredResolventKernel _ s.integrable_weight hz.ne')
  have hmRe : (∫ s,s.val.2.re ∂ν)=0 := by
    simpa only [hmean,Complex.I_re] using integral_re hanchor
  have hmIm : (∫ s,s.val.2.im ∂ν)=1 := by
    simpa only [hmean,Complex.I_im] using integral_im hanchor
  have heq : Complex.I = (1+z^2)*(∫ s,∫ x,anchoredResolventKernel z x ∂s.val.1.measure ∂ν)+z := by
    rw [← hzmean]
    simp only [anchoredNevanlinna]
    have hire : Integrable (fun s : AnchoredCountingState => (s.val.2.re:ℂ)) ν := hanchor.re.ofReal
    have hiim : Integrable (fun s : AnchoredCountingState => (s.val.2.im:ℂ)) ν := hanchor.im.ofReal
    have hs := integral_add (hire.add (hiim.const_mul z)) (hk.1.const_mul (1+z^2))
    have ht := integral_add hire (hiim.const_mul z)
    dsimp only [Pi.add_apply] at hs ht
    rw [hs,ht,integral_const_mul,integral_const_mul,
      integral_complex_ofReal,integral_complex_ofReal,hmRe,hmIm]
    simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_add,mul_one]
    ring
  have hp : z+Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith
  have hm : z-Complex.I ≠ 0 := sub_ne_zero.mpr hzi
  have hquad : 1+z^2 = (z-Complex.I)*(z+Complex.I) := by
    calc
      _ = z^2-Complex.I^2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [integral_weightedMeanCountingMeasure_resolvent,meanCountingMeasure,hk.2]
  apply (mul_left_cancel₀ (mul_ne_zero hm hp))
  rw [← hquad]
  have hi2 : (1+z^2)*(-(z+Complex.I)⁻¹) = Complex.I-z := by
    rw [hquad]
    field_simp
    ring
  rw [hi2]
  linear_combination -heq

end PolynomialWigner
