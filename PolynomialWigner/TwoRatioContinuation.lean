import PolynomialWigner.TwoRatioDeterminant
import PolynomialWigner.CauchyRatioContinuation

/-! The actual two-ratio hierarchy determinant on all denominator half-planes,
including matching numerator/denominator arguments. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

/-- The chamber formula continues after clearing all Cauchy denominators. -/
theorem expectedEntireRatios_two_cleared
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin 2 → Bool) (u v : Fin 2 → ℂ)
    (hv : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    expectedEntireCharacteristicRatios ν u v * Matrix.det (polynomialCauchyMatrix u v) =
      Matrix.det (exponentialCauchyMatrix η u v) := by
  apply expectedEntireRatio_cleared_of_chamber_determinant ν ha he η _ u v hv
  intro u' v' hz
  rw [expectedEntireRatioFunction_two_determinant ν hh ha he η u' v' hz]
  apply (polynomialCauchyRatio_eq_signed η u' v' ?_).symm
  intro i j hij
  have hc := orderedMixedDomain_collisionFree hz
  have h := hc (show Fin.append u' v' (Fin.castAdd 2 i) =
    Fin.append u' v' (Fin.natAdd 2 j) by
      simpa only [Fin.append_left,Fin.append_right] using hij)
  have hvv := congrArg Fin.val h
  change i.val=2+j.val at hvv
  have hi := i.isLt
  omega

/-- Actual expected ratios equal the pole-cleared determinant, even on the
matching diagonal; only collisions within each labelled family are excluded. -/
theorem expectedEntireRatios_two_polynomial_determinant
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin 2 → Bool) (u v : Fin 2 → ℂ)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hhalf : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    expectedEntireCharacteristicRatios ν u v = polynomialCauchyRatio η u v := by
  apply (eq_div_iff (polynomialCauchyMatrix_det_ne_zero u v hu hv)).mpr
  exact expectedEntireRatios_two_cleared ν hh ha he η u v hhalf

end PolynomialWigner
