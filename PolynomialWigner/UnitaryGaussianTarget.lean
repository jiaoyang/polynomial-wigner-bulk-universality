import PolynomialWigner.UnitaryHierarchySimplicity
import PolynomialWigner.GaussianBulkLimit
import PolynomialWigner.MeasurableSimpleConfigurations

/-! The actual GUE bulk law as a simple target process with intensity 1/π
and all compact counting moments. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace GaussianBulkReference

theorem gue_expected_interval_count (R : GaussianBulkReference .two)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ξ,(ξ.measure (Set.Icc a b)).toReal
      ∂(R.countingLaw : Measure LocalCountingMeasure)) = (b-a)/Real.pi := by
  rw [integral_toReal (LocalCountingMeasure.measurable_compact_mass isCompact_Icc).aemeasurable
    (Eventually.of_forall (fun ξ : LocalCountingMeasure => isCompact_Icc.measure_lt_top)),
    R.gue_lintegral_count measurableSet_Icc,ENNReal.toReal_mul,Real.volume_Icc,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

theorem gue_simple (R : GaussianBulkReference .two) :
    ∀ᵐξ∂(R.countingLaw : Measure LocalCountingMeasure),∀x : ℝ,ξ.measure {x} ≤ 1 := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  exact (ae_map_iff (measurable_fst.comp measurable_subtype_coe).aemeasurable
    LocalCountingMeasure.measurableSet_simple).mpr
      (ae_simple_of_exactHierarchy_two R.law R.hierarchy ha he)

/-- The reference is supplied by genuine Gaussian eigenvalue limits; every
field of the target process, including simplicity, is proved. -/
def gueTarget (R : GaussianBulkReference .two) : TargetProcess where
  law := R.countingLaw
  probability := inferInstance
  simple := R.gue_simple
  count_moments_integrable := fun _ _ q => R.countingLaw_count_moments isCompact_Icc q
  intensity := R.gue_expected_interval_count

end GaussianBulkReference

def unitaryGaussianTarget : TargetProcess := (gaussianBulkReference .two).gueTarget

@[simp] theorem unitaryGaussianTarget_law :
    unitaryGaussianTarget.law =
      ((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure) := rfl

end PolynomialWigner
