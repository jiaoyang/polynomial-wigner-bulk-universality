import PolynomialWigner.LoopEquations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Exact Gaussian integration by parts, with all boundary and integrability obligations proved. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 1000000

theorem hasDerivAt_standardGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  have hd := ((((hasDerivAt_id x).pow 2).neg).div_const 2).exp.const_mul
    ((Real.sqrt (2*Real.pi))⁻¹)
  have he : gaussianPDFReal 0 1 = fun y : ℝ =>
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-y^2/2) := by
    funext y
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [he]
  convert hd using 1 <;> simp only [id_eq] <;> ring

theorem gaussian_integrable_density_mul {f : ℝ → ℂ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => (gaussianPDFReal 0 1 x:ℂ)*f x) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num)] at hf
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun x => gaussianPDF_lt_top))).mp hf
  simpa only [toReal_gaussianPDF, Complex.real_smul] using h

theorem standardGaussian_integrationByParts_of_integrable
    {f df : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (df x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hdf : Integrable df (gaussianReal 0 1))
    (hxf : Integrable (fun x : ℝ => (x:ℂ)*f x) (gaussianReal 0 1)) :
    (∫ x : ℝ, (x:ℂ)*f x ∂gaussianReal 0 1)=∫ x, df x ∂gaussianReal 0 1 := by
  let u : ℝ → ℂ := fun x => (gaussianPDFReal 0 1 x:ℂ)
  let du : ℝ → ℂ := fun x => -(x:ℂ)*(gaussianPDFReal 0 1 x:ℂ)
  have hu (x : ℝ) : HasDerivAt u (du x) x := by
    simpa [u,du] using (hasDerivAt_standardGaussianPDF x).ofReal_comp
  have huf : Integrable (u*f) := gaussian_integrable_density_mul hf
  have hudf : Integrable (u*df) := gaussian_integrable_density_mul hdf
  have hduf : Integrable (du*f) := by
    have h := (gaussian_integrable_density_mul hxf).neg
    convert h using 1
    funext x
    simp only [Pi.mul_apply, Pi.neg_apply, du]
    ring
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable hu hd hudf hduf huf
  have he : (fun x => du x*f x) = fun x : ℝ => -((gaussianPDFReal 0 1 x:ℂ)*((x:ℂ)*f x)) := by
    funext x; dsimp [du]; ring
  rw [he, integral_neg, neg_neg] at hi
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  simpa only [Complex.real_smul, u] using hi.symm

theorem standardGaussian_integrationByParts_bounded
    {f df : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (df x) x)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, ‖f x‖≤C ∧ ‖df x‖≤C) :
    (∫ x : ℝ, (x:ℂ)*f x ∂gaussianReal 0 1)=∫ x, df x ∂gaussianReal 0 1 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hdfmeas : Measurable df := by
    have he : df=deriv f := funext (fun x => (hd x).deriv.symm)
    rw [he]
    exact measurable_deriv f
  have hf : Integrable f (gaussianReal 0 1) :=
    (integrable_const C).mono' hcont.aestronglyMeasurable (ae_of_all _ (fun x => (hb x).1))
  have hdf : Integrable df (gaussianReal 0 1) :=
    (integrable_const C).mono' hdfmeas.aestronglyMeasurable (ae_of_all _ (fun x => (hb x).2))
  have hxf : Integrable (fun x : ℝ => (x:ℂ)*f x) (gaussianReal 0 1) := by
    have hi : Integrable (fun x : ℝ => |x| * C) (gaussianReal 0 1) := by
      simpa using (gaussian_integrable_abs_pow 0 1 1).mul_const C
    apply hi.mono' (Complex.continuous_ofReal.mul hcont).aestronglyMeasurable
    filter_upwards [] with x
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg x)
  exact standardGaussian_integrationByParts_of_integrable hd hf hdf hxf

end PolynomialWigner
