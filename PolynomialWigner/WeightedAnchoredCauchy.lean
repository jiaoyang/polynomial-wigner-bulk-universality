import PolynomialWigner.WeightedCauchyKernel
import PolynomialWigner.LoopEquations

/-! The actual anchored Nevanlinna function and its analytic derivative are
integrals of the finite weighted Cauchy kernels, with the genuine real anchor
and linear coefficient displayed explicitly. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace PolynomialWigner
set_option maxHeartbeats 800000

 theorem nevanlinnaWeight_mul_weightedCauchyKernel {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    (nevanlinnaWeight a:ℂ)*weightedCauchyKernel z a=regularizedResolventKernel z a := by
  rw [weightedCauchyKernel_eq hz]
  dsimp [nevanlinnaWeight,regularizedResolventKernel]
  push_cast
  have ha : (1+(a:ℂ)^2)≠0 := by exact_mod_cast (by positivity : (1+a^2:ℝ)≠0)
  field_simp

 theorem nevanlinnaWeight_mul_weightedCauchyDerivative (z : ℂ) (a : ℝ) :
    (nevanlinnaWeight a:ℂ)*weightedCauchyDerivative z a=(((a:ℂ)-z)⁻¹)^2 := by
  dsimp [nevanlinnaWeight,weightedCauchyDerivative]
  push_cast
  have ha : (1+(a:ℂ)^2)≠0 := by exact_mod_cast (by positivity : (1+a^2:ℝ)≠0)
  field_simp

 theorem integral_weightedCauchyKernel_counting (s : AnchoredCountingState)
    {z : ℂ} (hz : z.im≠0) :
    (∫a,weightedCauchyKernel z a ∂weightedCountingStateMeasure s)=
      ∫a,regularizedResolventKernel z a ∂s.val.1.measure := by
  rw [weightedCountingStateMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun a=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg a),Complex.real_smul]
    exact nevanlinnaWeight_mul_weightedCauchyKernel hz a)

 theorem integral_weightedCauchyDerivative_counting (s : AnchoredCountingState) (z : ℂ) :
    (∫a,weightedCauchyDerivative z a ∂weightedCountingStateMeasure s)=
      ∫a,(((a:ℂ)-z)⁻¹)^2 ∂s.val.1.measure := by
  rw [weightedCountingStateMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun a=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg a),Complex.real_smul]
    exact nevanlinnaWeight_mul_weightedCauchyDerivative z a)

 theorem anchoredNevanlinna_eq_weightedCauchy (s : AnchoredCountingState)
    {z : ℂ} (hz : z.im≠0) :
    anchoredNevanlinna s z=(s.val.2.re:ℂ)+z*(anchoredLinearCoefficient s:ℂ)+
      ∫a,weightedCauchyKernel z a ∂weightedCountingStateMeasure s := by
  rw [integral_weightedCauchyKernel_counting s hz]
  exact anchoredNevanlinna_eq_regularized s hz

 theorem anchoredDerivative_eq_weightedCauchy (s : AnchoredCountingState)
    {z : ℂ} (hz : z.im≠0) :
    anchoredDerivative s z=(anchoredLinearCoefficient s:ℂ)+
      ∫a,weightedCauchyDerivative z a ∂weightedCountingStateMeasure s := by
  rw [integral_weightedCauchyDerivative_counting]
  exact anchoredDerivative_eq_integral s hz

 theorem deriv_anchoredNevanlinna_eq_weightedCauchy (s : AnchoredCountingState)
    {z : ℂ} (hz : z.im≠0) :
    deriv (anchoredNevanlinna s) z=(anchoredLinearCoefficient s:ℂ)+
      ∫a,weightedCauchyDerivative z a ∂weightedCountingStateMeasure s := by
  rw [deriv_anchoredNevanlinna s hz]
  exact anchoredDerivative_eq_weightedCauchy s hz

 theorem anchoredNevanlinna_eq_real_add_weightedCauchy (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) {z : ℂ} (hz : z.im≠0) :
    anchoredNevanlinna s z=(s.val.2.re:ℂ)+
      ∫a,weightedCauchyKernel z a ∂weightedCountingStateMeasure s := by
  simp only [anchoredNevanlinna_eq_weightedCauchy s hz,hs,Complex.ofReal_zero,mul_zero,add_zero]

 theorem anchoredDerivative_eq_weightedCauchy_of_zero (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) {z : ℂ} (hz : z.im≠0) :
    anchoredDerivative s z=∫a,weightedCauchyDerivative z a ∂weightedCountingStateMeasure s := by
  simp only [anchoredDerivative_eq_weightedCauchy s hz,hs,Complex.ofReal_zero,zero_add]

end PolynomialWigner
