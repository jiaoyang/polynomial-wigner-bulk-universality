import PolynomialWigner.WeightedCauchyRealShift
import PolynomialWigner.FiniteMeasureCubicRecovery

/-! Actual cubic and derivative-pair atom multiplicity recovery for anchored
counting states. The real anchor has been removed by proved vanishing error
estimates, rather than by changing the Nevanlinna function. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1200000

 theorem mul_conj_re_eq_norm_sq (z : ℂ) : (z*conj z).re=‖z‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

 theorem integrable_weightedCauchyTransform_cubic (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (fun x=>f x*‖weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
      (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im) := by
  have hi := (integrable_weightedCauchyCubic_product μ f hy hy1).integral_prod_left
  convert hi using 1
  ext x
  simp_rw [mul_assoc (f x),integral_const_mul]
  rw [integral_cubic_complex μ _ (integrable_weightedCauchyKernel μ (by simpa using hy.ne'))]
  rfl

 theorem integrable_weightedCauchyTransform_pair (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (fun x=>f x*((weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I))*
      conj (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I))).im) := by
  have hi := (integrable_weightedCauchyDerivativePair_product μ f hy hy1).integral_prod_left
  convert hi using 1
  ext x
  dsimp only
  rw [integral_const_mul,integral_derivative_pair_complex μ _ _
    (integrable_weightedCauchyDerivative μ (by simpa using hy.ne'))
    (integrable_weightedCauchyKernel μ (by simpa using hy.ne'))]
  rfl

 theorem real_shift_cubic_integral_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) (c : ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
    y^2*∫x,f x*‖(c:ℂ)+T x‖^2*((c:ℂ)+T x).im=
      (y^2*∫x,f x*‖T x‖^2*(T x).im)+
      y^2*∫x,f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*((c:ℂ)+T x).im-
        (T x*conj (T x)).re*(T x).im) := by
  dsimp only
  obtain ⟨B,C,hB,hC,h⟩ := real_shift_cubic_integral_bound f
  rw [←mul_add,←integral_add (integrable_weightedCauchyTransform_cubic μ f hy hy1)
    (h μ inferInstance c y hy hy1).1]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only;rw [mul_conj_re_eq_norm_sq,mul_conj_re_eq_norm_sq];ring)

 theorem real_shift_pair_integral_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) (c : ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
    let D := fun x=>weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)
    y^2*∫x,f x*(D x*conj ((c:ℂ)+T x)).im=
      (y^2*∫x,f x*(D x*conj (T x)).im)+
      y^2*∫x,f x*((D x*conj ((c:ℂ)+T x)).im-(D x*conj (T x)).im) := by
  dsimp only
  obtain ⟨C,hC,h⟩ := real_shift_pair_integral_bound f
  rw [←mul_add,←integral_add (integrable_weightedCauchyTransform_pair μ f hy hy1)
    (h μ inferInstance c y hy hy1).1]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by dsimp only;ring)

 theorem tendsto_integrated_anchored_cubic (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n^2*∫x,f x*
      ‖anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)‖^2*
      (anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im)
      atTop (𝓝 ((Real.pi/2)*∫x,f x*(s.val.1.measure {x}).toReal^2 ∂s.val.1.measure)) := by
  have h := (tendsto_weightedCountingCauchyCubic s f).add
    (tendsto_real_shift_cubic_error (weightedCountingStateMeasure s) f s.val.2.re)
  simp only [add_zero] at h
  apply h.congr
  intro n
  simp_rw [anchoredNevanlinna_eq_real_add_weightedCauchy s hs
    (show (((_:ℝ):ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I).im≠0 by simpa using (atomRecoveryHeight_pos n).ne')]
  exact (real_shift_cubic_integral_eq (weightedCountingStateMeasure s) f s.val.2.re
    (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).symm

 theorem tendsto_integrated_anchored_derivative_pair (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n^2*∫x,f x*
      (anchoredDerivative s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)*
        conj (anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))).im)
      atTop (𝓝 ((Real.pi/2)*∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure)) := by
  have h := (tendsto_weightedCountingCauchyDerivativePair s f).add
    (tendsto_real_shift_pair_error (weightedCountingStateMeasure s) f s.val.2.re)
  simp only [add_zero] at h
  apply h.congr
  intro n
  simp_rw [anchoredNevanlinna_eq_real_add_weightedCauchy s hs
    (show (((_:ℝ):ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I).im≠0 by simpa using (atomRecoveryHeight_pos n).ne'),
    anchoredDerivative_eq_weightedCauchy_of_zero s hs
    (show (((_:ℝ):ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I).im≠0 by simpa using (atomRecoveryHeight_pos n).ne')]
  exact (real_shift_pair_integral_eq (weightedCountingStateMeasure s) f s.val.2.re
    (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).symm

end PolynomialWigner
