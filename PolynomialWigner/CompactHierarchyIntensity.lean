import PolynomialWigner.HierarchyIntensity

/-! First moments of actual compact counting statistics, obtained by
integrating the proved intensity measure. -/
noncomputable section
open scoped CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem expected_compact_counting_statistic
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν)
    (f : ℝ →C_c ℝ) :
    Integrable (fun s : AnchoredCountingState => ∫x,f x ∂s.val.1.measure) ν ∧
      (∫s,∫x,f x ∂s.val.1.measure ∂ν) = Real.pi⁻¹ * ∫x,f x := by
  have hi : Integrable f (meanCountingMeasure ν) := by
    rw [meanCountingMeasure_eq_volume_div_pi ν hh ha he]
    exact (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).smul_measure
      ENNReal.ofReal_ne_top
  have hb := integral_bind_real ν (fun s => s.val.1.measure)
    measurable_anchored_counting_measure f f.continuous.measurable hi
    (fun s => f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
  refine ⟨hb.1,?_⟩
  rw [←hb.2]
  change (∫x,f x ∂meanCountingMeasure ν) = _
  rw [meanCountingMeasure_eq_volume_div_pi ν hh ha he,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),smul_eq_mul]

end PolynomialWigner
