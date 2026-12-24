import PolynomialWigner.GaussianCoordinates
import PolynomialWigner.CoordinateBlockMoments

/-! Positivity and lower bounds for the actual scalar Gaussian moments used
in the comparison of even matrix walks. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

theorem standardGaussian_even_moment_ge_one (p : ℕ) :
    1 ≤ ∫ x : ℝ, x^(2*p) ∂gaussianReal 0 1 := by
  have h := norm_integral_nat_pow_le (gaussianReal 0 1) p
    (gaussian_integrable_pow 0 1 2)
    (show Integrable (fun x : ℝ => ‖x^2‖^p) (gaussianReal 0 1) by
      simpa only [Real.norm_eq_abs,abs_pow,←pow_mul] using
        gaussian_integrable_abs_pow 0 1 (2*p))
  have h2 : (∫ x : ℝ,x^2 ∂gaussianReal 0 1)=1 := by
    simpa using gaussian_integral_sq 0 1
  simpa only [h2, norm_one,one_pow,Real.norm_eq_abs,abs_pow,←pow_mul,
    pow_mul,sq_abs] using h

theorem standardGaussian_odd_moment_eq_zero (p : ℕ) (hp : Odd p) :
    (∫ x : ℝ, x^p ∂gaussianReal 0 1)=0 := by
  have hm : (gaussianReal 0 1).map (fun x : ℝ=> -x)=gaussianReal 0 1 := by
    simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
  have h := integral_map_of_stronglyMeasurable
    (μ := gaussianReal 0 1) measurable_neg ((continuous_id.pow p).stronglyMeasurable)
  rw [hm] at h
  change (∫ x : ℝ,x^p ∂gaussianReal 0 1) =
    ∫ x : ℝ,(-x)^p ∂gaussianReal 0 1 at h
  simp_rw [hp.neg_pow,integral_neg] at h
  linarith

theorem standardGaussian_moment_nonneg (p : ℕ) :
    0 ≤ ∫ x : ℝ, x^p ∂gaussianReal 0 1 := by
  rcases Nat.even_or_odd p with hp|hp
  · exact integral_nonneg (fun x=>hp.pow_nonneg x)
  · rw [standardGaussian_odd_moment_eq_zero p hp]

end PolynomialWigner
