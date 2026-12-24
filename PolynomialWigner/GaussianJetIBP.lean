import PolynomialWigner.GaussianIntegrationByParts
import PolynomialWigner.GaussianComplexMoments
import PolynomialWigner.BivariateTaylor

/-! Exact Gaussian integration by parts for genuine real/imaginary entry jets. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace BivariateSmoothJet
variable (J : BivariateSmoothJet)

/-- Scaling one real Gaussian coordinate gives its actual squared scale. -/
theorem gaussian_real_scaled (a y : ℝ) {C : ℝ} (hC : 0≤C)
    (hb : ∀x,‖J.value (0,0) x y‖≤C ∧ ‖J.value (1,0) x y‖≤C) :
    (∫x : ℝ,(a*x:ℂ)*J.value (0,0) (a*x) y ∂gaussianReal 0 1)=
      (a:ℂ)^2 * ∫x : ℝ,J.value (1,0) (a*x) y ∂gaussianReal 0 1 := by
  have hd (x : ℝ) : HasDerivAt (fun t=>J.value (0,0) (a*t) y)
      ((a:ℂ)*J.value (1,0) (a*x) y) x := by
    simpa only [zero_add,mul_one,Function.comp_def,Complex.real_smul] using
      (J.deriv_x (0,0) (a*x) y).scomp x ((hasDerivAt_id x).const_mul a)
  have hbound (x : ℝ) : ‖J.value (0,0) (a*x) y‖≤(1+|a|)*C ∧
      ‖(a:ℂ)*J.value (1,0) (a*x) y‖≤(1+|a|)*C := by
    constructor
    · exact (hb (a*x)).1.trans (by nlinarith [abs_nonneg a])
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb (a*x)).2 (abs_nonneg a)).trans (by nlinarith)
  have he := standardGaussian_integrationByParts_bounded hd (by positivity : 0≤(1+|a|)*C) hbound
  rw [integral_const_mul] at he
  calc
    _ = (a:ℂ)*(∫x : ℝ,(x:ℂ)*J.value (0,0) (a*x) y ∂gaussianReal 0 1) := by
      rw [←integral_const_mul]
      congr 1
      funext x
      ring
    _ = _ := by rw [he];ring

/-- The imaginary coordinate has the same exact scaled identity. -/
theorem gaussian_imag_scaled (b x : ℝ) {C : ℝ} (hC : 0≤C)
    (hb : ∀y,‖J.value (0,0) x y‖≤C ∧ ‖J.value (0,1) x y‖≤C) :
    (∫y : ℝ,(b*y:ℂ)*J.value (0,0) x (b*y) ∂gaussianReal 0 1)=
      (b:ℂ)^2 * ∫y : ℝ,J.value (0,1) x (b*y) ∂gaussianReal 0 1 := by
  have hd (y : ℝ) : HasDerivAt (fun t=>J.value (0,0) x (b*t))
      ((b:ℂ)*J.value (0,1) x (b*y)) y := by
    simpa only [zero_add,mul_one,Function.comp_def,Complex.real_smul] using
      (J.deriv_y (0,0) x (b*y)).scomp y ((hasDerivAt_id y).const_mul b)
  have hbound (y : ℝ) : ‖J.value (0,0) x (b*y)‖≤(1+|b|)*C ∧
      ‖(b:ℂ)*J.value (0,1) x (b*y)‖≤(1+|b|)*C := by
    constructor
    · exact (hb (b*y)).1.trans (by nlinarith [abs_nonneg b])
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hb (b*y)).2 (abs_nonneg b)).trans (by nlinarith)
  have he := standardGaussian_integrationByParts_bounded hd (by positivity : 0≤(1+|b|)*C) hbound
  rw [integral_const_mul] at he
  calc
    _ = (b:ℂ)*(∫y : ℝ,(y:ℂ)*J.value (0,0) x (b*y) ∂gaussianReal 0 1) := by
      rw [←integral_const_mul]
      congr 1
      funext y
      ring
    _ = _ := by rw [he];ring

theorem gaussian_pair_scaled_real (a b : ℝ)
    (hF : Measurable (fun z : ℝ×ℝ=>J.value (0,0) z.1 z.2))
    (hD : Measurable (fun z : ℝ×ℝ=>J.value (1,0) z.1 z.2))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀x y,‖J.value (0,0) x y‖≤C ∧ ‖J.value (1,0) x y‖≤C) :
    (∫z : ℝ×ℝ,(a*z.1:ℂ)*J.value (0,0) (a*z.1) (b*z.2) ∂gaussianPairMeasure)=
      (a:ℂ)^2 * ∫z : ℝ×ℝ,J.value (1,0) (a*z.1) (b*z.2) ∂gaussianPairMeasure := by
  have hscale : Measurable (fun z : ℝ×ℝ=>(a*z.1,b*z.2)) :=
    (measurable_fst.const_mul a).prodMk (measurable_snd.const_mul b)
  have hFi : Integrable (fun z : ℝ×ℝ=>(a*z.1:ℂ)*J.value (0,0) (a*z.1) (b*z.2)) gaussianPairMeasure := by
    apply ((gaussianPair_integrable_fst 1).const_mul (|a| *C)).mono'
      ((measurable_fst.complex_ofReal.const_mul (a:ℂ)).mul (hF.comp hscale)).aestronglyMeasurable
    filter_upwards [] with z
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,pow_one,Function.comp_def]
    nlinarith [mul_le_mul_of_nonneg_left (hb (a*z.1) (b*z.2)).1 (mul_nonneg (abs_nonneg a) (abs_nonneg z.1))]
  have hDi : Integrable (fun z : ℝ×ℝ=>J.value (1,0) (a*z.1) (b*z.2)) gaussianPairMeasure :=
    (integrable_const C).mono' (hD.comp hscale).aestronglyMeasurable (ae_of_all _ (fun z=>(hb _ _).2))
  rw [gaussianPairMeasure,integral_prod_symm _ hFi,integral_prod_symm _ hDi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  exact J.gaussian_real_scaled a (b*y) hC (fun x=>hb x (b*y))

theorem gaussian_pair_scaled_imag (a b : ℝ)
    (hF : Measurable (fun z : ℝ×ℝ=>J.value (0,0) z.1 z.2))
    (hD : Measurable (fun z : ℝ×ℝ=>J.value (0,1) z.1 z.2))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀x y,‖J.value (0,0) x y‖≤C ∧ ‖J.value (0,1) x y‖≤C) :
    (∫z : ℝ×ℝ,(b*z.2:ℂ)*J.value (0,0) (a*z.1) (b*z.2) ∂gaussianPairMeasure)=
      (b:ℂ)^2 * ∫z : ℝ×ℝ,J.value (0,1) (a*z.1) (b*z.2) ∂gaussianPairMeasure := by
  have hscale : Measurable (fun z : ℝ×ℝ=>(a*z.1,b*z.2)) :=
    (measurable_fst.const_mul a).prodMk (measurable_snd.const_mul b)
  have hFi : Integrable (fun z : ℝ×ℝ=>(b*z.2:ℂ)*J.value (0,0) (a*z.1) (b*z.2)) gaussianPairMeasure := by
    apply ((gaussianPair_integrable_snd 1).const_mul (|b| *C)).mono'
      ((measurable_snd.complex_ofReal.const_mul (b:ℂ)).mul (hF.comp hscale)).aestronglyMeasurable
    filter_upwards [] with z
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,pow_one,Function.comp_def]
    nlinarith [mul_le_mul_of_nonneg_left (hb (a*z.1) (b*z.2)).1 (mul_nonneg (abs_nonneg b) (abs_nonneg z.2))]
  have hDi : Integrable (fun z : ℝ×ℝ=>J.value (0,1) (a*z.1) (b*z.2)) gaussianPairMeasure :=
    (integrable_const C).mono' (hD.comp hscale).aestronglyMeasurable (ae_of_all _ (fun z=>(hb _ _).2))
  rw [gaussianPairMeasure,integral_prod _ hFi,integral_prod _ hDi,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  exact J.gaussian_imag_scaled b (a*x) hC (fun y=>hb (a*x) y)

end BivariateSmoothJet
end PolynomialWigner
