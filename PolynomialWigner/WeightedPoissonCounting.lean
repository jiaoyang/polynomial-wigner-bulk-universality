import PolynomialWigner.WeightedPoissonPair
import PolynomialWigner.WeightedJointPoisson

/-! The weighted finite measure gives exactly the original counting-state
Poisson transform. The drift-free identity is deterministic. -/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem integral_weightedPoissonKernel_counting (s : AnchoredCountingState)
    {c : ℝ} (hc : 0<c) (x : ℝ) :
    (∫t,weightedPoissonKernel c x t ∂weightedCountingStateMeasure s) =
      ∫t,poissonKernel c (t-x) ∂s.val.1.measure :=
  weightedCountingStateMeasure_poisson s hc x

theorem anchoredNevanlinna_im_eq_weightedPoisson (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) {c : ℝ} (hc : 0<c) (x : ℝ) :
    (anchoredNevanlinna s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)).im =
      Real.pi*(∫t,weightedPoissonKernel c x t ∂weightedCountingStateMeasure s) := by
  rw [integral_weightedPoissonKernel_counting s hc x]
  rw [mul_comm Real.pi]
  apply (div_eq_iff Real.pi_ne_zero).mp
  have hz : (((x:ℂ)+(c⁻¹:ℝ)*Complex.I):ℂ).im≠0 := by simp [hc.ne']
  rw [anchoredNevanlinna_im_eq s hz,hs,mul_zero,zero_add,← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    simpa using (poissonKernel_eq_resolvent_im hc x t).symm)

end PolynomialWigner
