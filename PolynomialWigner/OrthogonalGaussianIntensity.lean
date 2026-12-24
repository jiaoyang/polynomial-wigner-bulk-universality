import PolynomialWigner.OrthogonalHierarchyIntensity
import PolynomialWigner.GaussianBulkLimit

/-! The intensity of the actual orthogonal Gaussian bulk reference. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace GaussianBulkReference

theorem goe_lintegral_count (R : GaussianBulkReference .one) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ξ,ξ.measure A ∂(R.countingLaw : Measure LocalCountingMeasure)) =
      ENNReal.ofReal Real.pi⁻¹*volume A := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  change (∫⁻ξ,ξ.measure A ∂Measure.map (fun s : AnchoredCountingState=>s.val.1)
    (R.law : Measure AnchoredCountingState))=_
  calc
    _ = ∫⁻s : AnchoredCountingState,s.val.1.measure A ∂R.law :=
      lintegral_map (LocalCountingMeasure.measurable_mass hA)
        (measurable_fst.comp measurable_subtype_coe)
    _ = _ := orthogonal_lintegral_count_eq_volume_div_pi R.law R.hierarchy ha he hA

theorem goe_expected_interval_count (R : GaussianBulkReference .one)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ξ,(ξ.measure (Set.Icc a b)).toReal
      ∂(R.countingLaw : Measure LocalCountingMeasure)) = (b-a)/Real.pi := by
  rw [integral_toReal (LocalCountingMeasure.measurable_compact_mass isCompact_Icc).aemeasurable
    (Eventually.of_forall (fun ξ : LocalCountingMeasure => isCompact_Icc.measure_lt_top)),
    R.goe_lintegral_count measurableSet_Icc,ENNReal.toReal_mul,Real.volume_Icc,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

end GaussianBulkReference
end PolynomialWigner
