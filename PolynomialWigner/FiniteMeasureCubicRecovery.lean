import PolynomialWigner.WeightedCauchyFubini
import PolynomialWigner.CubicCauchyLimits
import PolynomialWigner.DiagonalCubicCountingMeasure

/-! Finite-measure dominated convergence for cubic and derivative collisions,
and their exact particle multiplicity limits. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1600000

theorem tendsto_weightedCauchyCubic_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => (atomRecoveryHeight n)^2*∫x,f x*
      ‖∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂μ‖^2*
      (∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂μ).im)
      atTop (𝓝 ((Real.pi/2)*∫abc : ℝ×(ℝ×ℝ),if abc.1=abc.2.2 ∧ abc.2.1=abc.2.2 then
        f abc.2.2/(nevanlinnaWeight abc.1*nevanlinnaWeight abc.2.1*nevanlinnaWeight abc.2.2) else 0
        ∂μ.prod (μ.prod μ))) := by
  obtain ⟨C,hC,hb⟩ := exists_weightedCauchyCubicIntegral_bound f
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ.prod (μ.prod μ))
    (F:=fun n abc=>weightedCauchyCubicIntegral f (atomRecoveryHeight n) abc.1 abc.2.1 abc.2.2)
    (f:=fun abc=>(Real.pi/2)*(if abc.1=abc.2.2 ∧ abc.2.1=abc.2.2 then
      f abc.2.2/(nevanlinnaWeight abc.1*nevanlinnaWeight abc.2.1*nevanlinnaWeight abc.2.2) else 0))
    (fun _=>C) (fun n=>?_) (integrable_const C)
    (fun n=>Eventually.of_forall fun abc=>hb _ (atomRecoveryHeight_pos n)
      (atomRecoveryHeight_le_one n) abc.1 abc.2.1 abc.2.2)
    (Eventually.of_forall fun abc=>tendsto_weightedCauchyCubicIntegral f abc.1 abc.2.1 abc.2.2)
  · rw [integral_const_mul] at hlim
    exact hlim.congr (fun n=>(weightedCauchyCubic_measure_eq μ f
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).symm)
  · exact ((integrable_weightedCauchyCubic_product μ f
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).integral_prod_right.aestronglyMeasurable.const_mul
        ((atomRecoveryHeight n)^2))

theorem tendsto_weightedCauchyDerivativePair_measure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => (atomRecoveryHeight n)^2*∫x,f x*
      ((∫a,weightedCauchyDerivative ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂μ)*
      conj (∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂μ)).im)
      atTop (𝓝 ((Real.pi/2)*∫ab : ℝ×ℝ,if ab.1=ab.2 then
        f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0 ∂μ.prod μ)) := by
  obtain ⟨C,hC,hb⟩ := exists_weightedCauchyDerivativePairIntegral_bound f
  have hlim := tendsto_integral_of_dominated_convergence (μ:=μ.prod μ)
    (F:=fun n ab=>weightedCauchyDerivativePairIntegral f (atomRecoveryHeight n) ab.1 ab.2)
    (f:=fun ab=>(Real.pi/2)*(if ab.1=ab.2 then
      f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0))
    (fun _=>C) (fun n=>?_) (integrable_const C)
    (fun n=>Eventually.of_forall fun ab=>hb _ (atomRecoveryHeight_pos n)
      (atomRecoveryHeight_le_one n) ab.1 ab.2)
    (Eventually.of_forall fun ab=>tendsto_weightedCauchyDerivativePairIntegral f ab.1 ab.2)
  · rw [integral_const_mul] at hlim
    exact hlim.congr (fun n=>(weightedCauchyDerivativePair_measure_eq μ f
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).symm)
  · exact ((integrable_weightedCauchyDerivativePair_product μ f
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).integral_prod_right.aestronglyMeasurable.const_mul
        ((atomRecoveryHeight n)^2))

theorem tendsto_weightedCountingCauchyCubic (s : AnchoredCountingState) (f : ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => (atomRecoveryHeight n)^2*∫x,f x*
      ‖∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂weightedCountingStateMeasure s‖^2*
      (∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂weightedCountingStateMeasure s).im)
      atTop (𝓝 ((Real.pi/2)*∫x,f x*(s.val.1.measure {x}).toReal^2 ∂s.val.1.measure)) := by
  simpa only [weightedCountingStateMeasure_full_diagonal_triple] using
    tendsto_weightedCauchyCubic_measure (weightedCountingStateMeasure s) f

theorem tendsto_weightedCountingCauchyDerivativePair (s : AnchoredCountingState) (f : ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => (atomRecoveryHeight n)^2*∫x,f x*
      ((∫a,weightedCauchyDerivative ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂weightedCountingStateMeasure s)*
      conj (∫a,weightedCauchyKernel ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a ∂weightedCountingStateMeasure s)).im)
      atTop (𝓝 ((Real.pi/2)*∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure)) := by
  simpa only [weightedCountingStateMeasure_diagonal] using
    tendsto_weightedCauchyDerivativePair_measure (weightedCountingStateMeasure s) f

end PolynomialWigner
