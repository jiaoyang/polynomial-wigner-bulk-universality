import PolynomialWigner.OrthogonalHierarchySimplicity
import PolynomialWigner.OrthogonalGaussianIntensity
import PolynomialWigner.UnitaryGaussianTarget

/-! Both actual Gaussian bulk limits are simple target processes with
intensity dx/π and all compact counting moments. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace GaussianBulkReference

theorem goe_simple (R : GaussianBulkReference .one) :
    ∀ᵐξ∂(R.countingLaw : Measure LocalCountingMeasure),∀x : ℝ,ξ.measure {x} ≤ 1 := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  exact (ae_map_iff (measurable_fst.comp measurable_subtype_coe).aemeasurable
    LocalCountingMeasure.measurableSet_simple).mpr
      (orthogonal_ae_simple_of_exactHierarchy R.law R.hierarchy ha he)

def goeTarget (R : GaussianBulkReference .one) : TargetProcess where
  law := R.countingLaw
  probability := inferInstance
  simple := R.goe_simple
  count_moments_integrable := fun _ _ q => R.countingLaw_count_moments isCompact_Icc q
  intensity := R.goe_expected_interval_count

end GaussianBulkReference

def orthogonalGaussianTarget : TargetProcess := (gaussianBulkReference .one).goeTarget

@[simp] theorem orthogonalGaussianTarget_law :
    orthogonalGaussianTarget.law =
      ((gaussianBulkReference .one).countingLaw : Measure LocalCountingMeasure) := rfl

/-- Sineβ in the article's normalization, constructed as the actual full
Gaussian bulk limit. Both simplicity and intensity are proved internally. -/
def gaussianTarget : Beta → TargetProcess
  | .one => orthogonalGaussianTarget
  | .two => unitaryGaussianTarget

@[simp] theorem gaussianTarget_law (β : Beta) :
    (gaussianTarget β).law =
      ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) := by
  cases β <;> rfl

end PolynomialWigner
