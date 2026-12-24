import PolynomialWigner.TwoResolventMomentFormula
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The integrated Poisson-square expectation and its small-height limit.
Joint measurability and genuine Fubini integrability are proved from the
actual second resolvent moment, with no exchange-of-limit assumption. -/
noncomputable section
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

 theorem continuous_horizontal_anchoredNevanlinna (s : AnchoredCountingState)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ=>anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (differentiableAt_anchoredNevanlinna s (z:=(x:ℂ)+(y:ℂ)*Complex.I)
    (by simpa using hy.ne')).continuousAt.comp (f:=fun t : ℝ=>(t:ℂ)+(y:ℂ)*Complex.I)
      (show ContinuousAt (fun t : ℝ=>(t:ℂ)+(y:ℂ)*Complex.I) x by fun_prop)

 theorem measurable_horizontal_poisson_square {y : ℝ} (hy : 0 < y) (f : ℝ→C_c ℝ) :
    Measurable (Function.uncurry (fun x : ℝ=>fun s : AnchoredCountingState=>
      f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro s
    exact f.continuous.mul ((Complex.continuous_im.comp (continuous_horizontal_anchoredNevanlinna s hy)).pow 2)
  · intro x
    exact measurable_const.mul
      ((Complex.continuous_im.comp (continuous_anchoredNevanlinna (by simpa using hy.ne'))).measurable.pow_const 2)

 theorem integrable_poisson_square_test (s : AnchoredCountingState)
    {y : ℝ} (hy : 0 < y) (f : ℝ→C_c ℝ) :
    Integrable (fun x : ℝ=>f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) :=
  (f.continuous.mul ((Complex.continuous_im.comp
    (continuous_horizontal_anchoredNevanlinna s hy)).pow 2)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right

 theorem measurable_integrated_poisson_square {y : ℝ} (hy : 0 < y) (f : ℝ→C_c ℝ) :
    Measurable (fun s : AnchoredCountingState=>y*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2)) :=
  measurable_const.mul (measurable_horizontal_poisson_square hy f).stronglyMeasurable.integral_prod_left.measurable

 theorem integrated_poisson_square_nonneg {y : ℝ} (hy : 0 ≤ y) (f : ℝ→C_c ℝ)
    (hf : ∀x,0 ≤ f x) (s : AnchoredCountingState) :
    0 ≤ y*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) :=
  mul_nonneg hy (integral_nonneg (fun x=>mul_nonneg (hf x) (sq_nonneg _)))

 theorem integrable_horizontal_poisson_square
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {y : ℝ} (hy : 0 < y) (f : ℝ→C_c ℝ) :
    Integrable (Function.uncurry (fun x : ℝ=>fun s : AnchoredCountingState=>
      f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2)) (volume.prod ν) := by
  let F := fun x : ℝ=>fun s : AnchoredCountingState=>f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2
  let C := 1+(1-Real.exp (-4*y))/(8*y^2)
  have hpoint (x : ℝ) : Integrable (fun s=>(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) ν ∧
      (∫s,(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2 ∂ν)=C := by
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using
      integral_anchoredNevanlinna_im_sq ν hh ha he (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy)
  apply (integrable_prod_iff (measurable_horizontal_poisson_square hy f).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun x=>(hpoint x).1.const_mul (f x)),?_⟩
  have hnorm (x : ℝ) : (∫s,‖F x s‖ ∂ν)=‖f x‖*C := by
    simp only [F,norm_mul,norm_pow,Real.norm_eq_abs,sq_abs,integral_const_mul,(hpoint x).2]
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=(volume : Measure ℝ)) f.hasCompactSupport).norm.mul_const C
  exact hi.congr (Eventually.of_forall (fun x=>(hnorm x).symm))

 theorem expected_integrated_poisson_square
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {y : ℝ} (hy : 0 < y) (f : ℝ→C_c ℝ) :
    Integrable (fun s : AnchoredCountingState=>y*∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) ν ∧
    (∫s,y*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) ∂ν)=
      (y+(1-Real.exp (-4*y))/(8*y))*(∫x,f x) := by
  have hi := integrable_horizontal_poisson_square ν hh ha he hy f
  refine ⟨hi.integral_prod_right.const_mul y,?_⟩
  rw [integral_const_mul,←integral_integral_swap hi]
  have hpoint (x : ℝ) : (∫s,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2 ∂ν)=
      f x*(1+(1-Real.exp (-4*y))/(8*y^2)) := by
    rw [integral_const_mul]
    congr 1
    simpa using (integral_anchoredNevanlinna_im_sq ν hh ha he
      (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy)).2
  simp_rw [hpoint]
  rw [integral_mul_const]
  field_simp
  ring

 theorem tendsto_poisson_square_coefficient :
    Tendsto (fun y : ℝ=>y+(1-Real.exp (-4*y))/(8*y)) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hd : HasDerivAt (fun y : ℝ=>Real.exp (-4*y)) (-4) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-4)).exp
  have hs := hd.tendsto_slope_zero_right
  simp only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul] at hs
  have ht := (tendsto_id.mono_left nhdsWithin_le_nhds).add (hs.const_mul (-(1/8:ℝ)))
  norm_num only [mul_neg,neg_mul,neg_neg] at ht
  convert ht using 1
  funext y
  dsimp
  ring

 theorem tendsto_expected_integrated_poisson_square
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ→C_c ℝ) :
    Tendsto (fun y : ℝ=>∫s,y*(∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im^2) ∂ν)
      (𝓝[>] 0) (𝓝 ((1/2)*(∫x,f x))) := by
  apply (tendsto_poisson_square_coefficient.mul_const (∫x,f x)).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (expected_integrated_poisson_square ν hh ha he hy f).2.symm

 theorem tendsto_expected_integrated_poisson_square_recovery
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ→C_c ℝ) :
    Tendsto (fun n : ℕ=>∫s,atomRecoveryHeight n*(∫x,
      f x*(anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im^2) ∂ν)
      atTop (𝓝 ((1/2)*(∫x,f x))) := by
  have hheight : Tendsto atomRecoveryHeight atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_atomRecoveryHeight,Eventually.of_forall atomRecoveryHeight_pos⟩
  exact (tendsto_expected_integrated_poisson_square ν hh ha he f).comp hheight

end PolynomialWigner
