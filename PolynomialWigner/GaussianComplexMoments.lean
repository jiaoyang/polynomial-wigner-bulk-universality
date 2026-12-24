import PolynomialWigner.LoopEquations
import Mathlib.MeasureTheory.Integral.Prod

/-! Moments of a genuine circular complex Gaussian, obtained from two independent real Gaussians. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000

def gaussianPairMeasure : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure gaussianPairMeasure :=
  inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem gaussianPair_integrable_fst (q : ℕ) :
    Integrable (fun z : ℝ×ℝ => |z.1|^q) gaussianPairMeasure := by
  have h : Integrable (fun x : ℝ => |x|^q)
      (gaussianPairMeasure.map Prod.fst) := by
    simpa [gaussianPairMeasure] using gaussian_integrable_abs_pow 0 1 q
  exact h.comp_measurable measurable_fst

theorem gaussianPair_integrable_snd (q : ℕ) :
    Integrable (fun z : ℝ×ℝ => |z.2|^q) gaussianPairMeasure := by
  have h : Integrable (fun x : ℝ => |x|^q)
      (gaussianPairMeasure.map Prod.snd) := by
    simpa [gaussianPairMeasure] using gaussian_integrable_abs_pow 0 1 q
  exact h.comp_measurable measurable_snd

def circularGaussian (z : ℝ × ℝ) : ℂ := ((z.1:ℂ)+(z.2:ℂ)*Complex.I)/(Real.sqrt 2:ℂ)

theorem circularGaussian_continuous : Continuous circularGaussian := by
  unfold circularGaussian
  fun_prop

theorem circularGaussian_norm_le (z : ℝ × ℝ) :
    ‖circularGaussian z‖ ≤ |z.1|+|z.2| := by
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (2:ℝ), Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  unfold circularGaussian
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_self (norm_nonneg _) hs).trans
  simpa using norm_add_le ((z.1:ℂ)) ((z.2:ℂ)*Complex.I)

theorem circularGaussian_integrable_norm_pow (q : ℕ) :
    Integrable (fun z => ‖circularGaussian z‖^q) gaussianPairMeasure := by
  apply (((gaussianPair_integrable_fst q).add
    (gaussianPair_integrable_snd q)).const_mul (2^(q-1):ℝ)).mono'
    (circularGaussian_continuous.norm.pow q).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (circularGaussian_norm_le z) q).trans
    (add_pow_le (abs_nonneg z.1) (abs_nonneg z.2) q)

theorem circularGaussian_integrable : Integrable circularGaussian gaussianPairMeasure := by
  rw [← integrable_norm_iff circularGaussian_continuous.aestronglyMeasurable]
  simpa using circularGaussian_integrable_norm_pow 1

theorem gaussianPair_integrable_fst_real : Integrable (fun z : ℝ×ℝ => z.1) gaussianPairMeasure := by
  exact (gaussianPair_integrable_fst 1).mono' continuous_fst.aestronglyMeasurable
    (ae_of_all _ (fun z => by simp))

theorem gaussianPair_integrable_snd_real : Integrable (fun z : ℝ×ℝ => z.2) gaussianPairMeasure := by
  exact (gaussianPair_integrable_snd 1).mono' continuous_snd.aestronglyMeasurable
    (ae_of_all _ (fun z => by simp))

theorem gaussianPair_integral_fst : (∫ z : ℝ×ℝ, z.1 ∂gaussianPairMeasure)=0 := by
  simpa [gaussianPairMeasure, gaussian_integral_id] using
    integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x : ℝ => x)

theorem gaussianPair_integral_snd : (∫ z : ℝ×ℝ, z.2 ∂gaussianPairMeasure)=0 := by
  simpa [gaussianPairMeasure, gaussian_integral_id] using
    integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x : ℝ => x)

theorem circularGaussian_centered : (∫ z, circularGaussian z ∂gaussianPairMeasure)=0 := by
  unfold circularGaussian
  rw [integral_div, integral_add gaussianPair_integrable_fst_real.ofReal
    (gaussianPair_integrable_snd_real.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, gaussianPair_integral_fst,
    gaussianPair_integral_snd]
  simp

theorem circularGaussian_norm_sq (z : ℝ×ℝ) :
    ‖circularGaussian z‖^2 = (z.1^2+z.2^2)/2 := by
  unfold circularGaussian
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ)≤2), Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two]

theorem gaussianPair_integral_fst_sq : (∫ z : ℝ×ℝ, z.1^2 ∂gaussianPairMeasure)=1 := by
  have h : (∫ z : ℝ×ℝ, z.1^2 ∂gaussianPairMeasure) =
      ∫ x : ℝ, x^2 ∂gaussianReal 0 1 := by
    simpa [gaussianPairMeasure] using
      integral_fun_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x : ℝ => x^2)
  rw [h]
  simpa using gaussian_integral_sq 0 1

theorem gaussianPair_integral_snd_sq : (∫ z : ℝ×ℝ, z.2^2 ∂gaussianPairMeasure)=1 := by
  have h : (∫ z : ℝ×ℝ, z.2^2 ∂gaussianPairMeasure) =
      ∫ x : ℝ, x^2 ∂gaussianReal 0 1 := by
    simpa [gaussianPairMeasure] using
      integral_fun_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (fun x : ℝ => x^2)
  rw [h]
  simpa using gaussian_integral_sq 0 1

theorem gaussianPair_integrable_fst_sq : Integrable (fun z : ℝ×ℝ => z.1^2)
    gaussianPairMeasure := by simpa only [sq_abs] using gaussianPair_integrable_fst 2

theorem gaussianPair_integrable_snd_sq : Integrable (fun z : ℝ×ℝ => z.2^2)
    gaussianPairMeasure := by simpa only [sq_abs] using gaussianPair_integrable_snd 2

theorem circularGaussian_variance : (∫ z, ‖circularGaussian z‖^2 ∂gaussianPairMeasure)=1 := by
  simp_rw [circularGaussian_norm_sq]
  rw [integral_div, integral_add gaussianPair_integrable_fst_sq gaussianPair_integrable_snd_sq,
    gaussianPair_integral_fst_sq, gaussianPair_integral_snd_sq]
  norm_num

theorem gaussianPair_integrable_mul : Integrable (fun z : ℝ×ℝ => z.1*z.2)
    gaussianPairMeasure := by
  apply ((gaussianPair_integrable_fst_sq.add gaussianPair_integrable_snd_sq)).mono'
    (continuous_fst.mul continuous_snd).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs, abs_mul]
  change |z.1| * |z.2| ≤ z.1^2+z.2^2
  nlinarith [sq_nonneg (|z.1|-|z.2|), sq_abs z.1, sq_abs z.2]

theorem gaussianPair_integral_mul : (∫ z : ℝ×ℝ, z.1*z.2 ∂gaussianPairMeasure)=0 := by
  simpa [gaussianPairMeasure, gaussian_integral_id] using
    integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun x : ℝ => x) (fun y : ℝ => y)

theorem circularGaussian_sq (z : ℝ×ℝ) :
    circularGaussian z ^ 2 = ((z.1^2-z.2^2:ℝ):ℂ)/2+
      (((z.1*z.2:ℝ):ℂ)*Complex.I) := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  unfold circularGaussian
  rw [div_pow, hs]
  push_cast
  linear_combination z.2^2/2*Complex.I_sq

theorem circularGaussian_second_moment : (∫ z, circularGaussian z^2 ∂gaussianPairMeasure)=0 := by
  simp_rw [circularGaussian_sq]
  rw [integral_add
      ((gaussianPair_integrable_fst_sq.sub gaussianPair_integrable_snd_sq).ofReal.div_const _)
      (gaussianPair_integrable_mul.ofReal.mul_const _),
    integral_div, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_sub gaussianPair_integrable_fst_sq gaussianPair_integrable_snd_sq,
    gaussianPair_integral_fst_sq, gaussianPair_integral_snd_sq, gaussianPair_integral_mul]
  simp

end PolynomialWigner
