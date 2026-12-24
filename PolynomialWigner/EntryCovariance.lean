import PolynomialWigner.Model
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Integration
import Mathlib.Tactic.Linarith

/-!
# Coordinate second moments from the Wigner assumptions

These proofs derive the real coordinate covariance used in Section 3.3 from
the actual `WignerInput` moment assumptions. In particular, the real and
imaginary parts of one complex entry are only proved to be uncorrelated;
their independence is neither assumed nor needed.
-/

noncomputable section

open MeasureTheory

namespace PolynomialWigner

private theorem complex_re_sq_formula (z : ℂ) :
    z.re ^ 2 = (‖z‖ ^ 2 + (z ^ 2).re) / 2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

private theorem complex_im_sq_formula (z : ℂ) :
    z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := by
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re]
  ring

private theorem complex_re_mul_im_formula (z : ℂ) :
    z.re * z.im = (z ^ 2).im / 2 := by
  simp only [pow_two, Complex.mul_im]
  ring

section RandomComplexVariable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℂ}

/-- Square integrability of the norm makes the complex square integrable. -/
theorem integrable_complex_square (hZ : Measurable Z)
    (h₂ : Integrable (fun ω => ‖Z ω‖ ^ 2) μ) :
    Integrable (fun ω => Z ω ^ 2) μ := by
  apply h₂.mono' (hZ.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by simp)

/-- All scalar products within one entry block are integrable; this uses
the second norm moment, not independence of the scalar coordinates. -/
theorem integrable_complex_coordinate_products (hZ : Measurable Z)
    (h₂ : Integrable (fun ω => ‖Z ω‖ ^ 2) μ) :
    Integrable (fun ω => (Z ω).re ^ 2) μ ∧
    Integrable (fun ω => (Z ω).im ^ 2) μ ∧
    Integrable (fun ω => (Z ω).re * (Z ω).im) μ := by
  have hs := integrable_complex_square hZ h₂
  have hsre : Integrable (fun ω => (Z ω ^ 2).re) μ := by
    simpa only [RCLike.re_to_complex] using hs.re
  have hsim : Integrable (fun ω => (Z ω ^ 2).im) μ := by
    simpa only [RCLike.im_to_complex] using hs.im
  constructor
  · simpa only [Pi.add_apply, ← complex_re_sq_formula] using (h₂.add hsre).div_const 2
  constructor
  · simpa only [Pi.sub_apply, ← complex_im_sq_formula] using (h₂.sub hsre).div_const 2
  · simpa only [← complex_re_mul_im_formula] using hsim.div_const 2

/-- Vanishing complex second moment forces equal coordinate variances and
zero real--imaginary covariance. -/
theorem complex_coordinate_second_moments (hZ : Measurable Z)
    (h₂ : Integrable (fun ω => ‖Z ω‖ ^ 2) μ) (s : ℝ)
    (hnorm : (∫ ω, ‖Z ω‖ ^ 2 ∂μ) = s)
    (hsquare : (∫ ω, Z ω ^ 2 ∂μ) = 0) :
    (∫ ω, (Z ω).re ^ 2 ∂μ) = s / 2 ∧
    (∫ ω, (Z ω).im ^ 2 ∂μ) = s / 2 ∧
    (∫ ω, (Z ω).re * (Z ω).im ∂μ) = 0 := by
  have hs := integrable_complex_square hZ h₂
  have hsre : Integrable (fun ω => (Z ω ^ 2).re) μ := by
    simpa only [RCLike.re_to_complex] using hs.re
  have hsim : Integrable (fun ω => (Z ω ^ 2).im) μ := by
    simpa only [RCLike.im_to_complex] using hs.im
  have hre : (∫ ω, (Z ω ^ 2).re ∂μ) = 0 := by
    simpa only [hsquare, RCLike.re_to_complex, Complex.zero_re] using integral_re hs
  have him : (∫ ω, (Z ω ^ 2).im ∂μ) = 0 := by
    simpa only [hsquare, RCLike.im_to_complex, Complex.zero_im] using integral_im hs
  constructor
  · simp_rw [complex_re_sq_formula]
    rw [integral_div, integral_add h₂ hsre, hnorm, hre, add_zero]
  constructor
  · simp_rw [complex_im_sq_formula]
    rw [integral_div, integral_sub h₂ hsre, hnorm, hre, sub_zero]
  · simp_rw [complex_re_mul_im_formula]
    rw [integral_div, him, zero_div]

end RandomComplexVariable

/-- Select a real coordinate of a complex entry: `false` means real part and
`true` means imaginary part. -/
def entryCoordinate (imaginary : Bool) (z : ℂ) : ℝ :=
  if imaginary then z.im else z.re

theorem measurable_entryCoordinate (c : Bool) : Measurable (entryCoordinate c) := by
  cases c
  · exact Complex.continuous_re.measurable
  · exact Complex.continuous_im.measurable

namespace WignerInput

variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Entry integrability follows from the supplied first norm moment. -/
theorem entry_integrable (N : ℕ) (r : Fin k) (i j : Fin N) :
    Integrable (fun ω => W.X N r ω i j) μ := by
  apply (W.moment_integrable N r i j 1).mono' (W.measurable_entry N r i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ω => by simp)

/-- The real and imaginary coordinate means both vanish. -/
theorem coordinate_means (N : ℕ) (r : Fin k) (i j : Fin N) :
    (∫ ω, (W.X N r ω i j).re ∂μ) = 0 ∧
    (∫ ω, (W.X N r ω i j).im ∂μ) = 0 := by
  constructor
  · simpa only [W.centered N r i j, RCLike.re_to_complex, Complex.zero_re] using
      integral_re (W.entry_integrable N r i j)
  · simpa only [W.centered N r i j, RCLike.im_to_complex, Complex.zero_im] using
      integral_im (W.entry_integrable N r i j)

theorem coordinate_integrable (N : ℕ) (r : Fin k) (i j : Fin N) (c : Bool) :
    Integrable (fun ω => entryCoordinate c (W.X N r ω i j)) μ := by
  cases c
  · simpa only [entryCoordinate, Bool.false_eq_true, ↓reduceIte, RCLike.re_to_complex] using
      (W.entry_integrable N r i j).re
  · simpa only [entryCoordinate, ↓reduceIte, RCLike.im_to_complex] using
      (W.entry_integrable N r i j).im

theorem coordinate_mean_eq_zero (N : ℕ) (r : Fin k) (i j : Fin N) (c : Bool) :
    (∫ ω, entryCoordinate c (W.X N r ω i j) ∂μ) = 0 := by
  cases c
  · exact (W.coordinate_means N r i j).1
  · exact (W.coordinate_means N r i j).2

/-- Scalar coordinates belonging to different upper-triangular entry
blocks have zero covariance. Independence is only used between blocks. -/
theorem distinct_coordinate_covariance (N : ℕ) (a b : EntryIndex k N) (hab : a ≠ b)
    (c d : Bool) :
    (∫ ω, entryCoordinate c (W.X N a.1 ω a.2.1.1 a.2.1.2) *
      entryCoordinate d (W.X N b.1 ω b.2.1.1 b.2.1.2) ∂μ) = 0 := by
  have hind := ((W.independent_entries N).indepFun hab).comp
    (measurable_entryCoordinate c) (measurable_entryCoordinate d)
  have hi := hind.integral_mul_of_integrable
    (W.coordinate_integrable N a.1 a.2.1.1 a.2.1.2 c)
    (W.coordinate_integrable N b.1 b.2.1.1 b.2.1.2 d)
  simpa only [Function.comp_def, Pi.mul_apply, W.coordinate_mean_eq_zero, zero_mul] using hi

/-- The product in the preceding zero-covariance identity is integrable. -/
theorem distinct_coordinate_product_integrable (N : ℕ) (a b : EntryIndex k N) (hab : a ≠ b)
    (c d : Bool) :
    Integrable (fun ω => entryCoordinate c (W.X N a.1 ω a.2.1.1 a.2.1.2) *
      entryCoordinate d (W.X N b.1 ω b.2.1.1 b.2.1.2)) μ := by
  have hind := ((W.independent_entries N).indepFun hab).comp
    (measurable_entryCoordinate c) (measurable_entryCoordinate d)
  exact hind.integrable_mul
    (W.coordinate_integrable N a.1 a.2.1.1 a.2.1.2 c)
    (W.coordinate_integrable N b.1 b.2.1.1 b.2.1.2 d)

/-- The scalar coordinate products required by the second-cumulant
contraction are integrable. -/
theorem coordinate_products_integrable (N : ℕ) (r : Fin k) (i j : Fin N) :
    Integrable (fun ω => (W.X N r ω i j).re ^ 2) μ ∧
    Integrable (fun ω => (W.X N r ω i j).im ^ 2) μ ∧
    Integrable (fun ω => (W.X N r ω i j).re * (W.X N r ω i j).im) μ :=
  integrable_complex_coordinate_products (W.measurable_entry N r i j)
    (W.moment_integrable N r i j 2)

/-- In the complex class each off-diagonal coordinate has variance
`1/(2N)` and the two coordinates have covariance zero. -/
theorem complex_coordinate_variances (hβ : β = .two) (N : ℕ) (hN : 0 < N)
    (r : Fin k) (i j : Fin N) (hij : i < j) :
    (∫ ω, (W.X N r ω i j).re ^ 2 ∂μ) = (N : ℝ)⁻¹ / 2 ∧
    (∫ ω, (W.X N r ω i j).im ^ 2 ∂μ) = (N : ℝ)⁻¹ / 2 ∧
    (∫ ω, (W.X N r ω i j).re * (W.X N r ω i j).im ∂μ) = 0 :=
  complex_coordinate_second_moments (W.measurable_entry N r i j)
    (W.moment_integrable N r i j 2) _ (W.variance N hN r i j hij)
    (W.complex_second_moment hβ N r i j hij)

/-- In the real class the real coordinate has variance `1/N`; the
imaginary coordinate and mixed second moment vanish. -/
theorem real_coordinate_variances (hβ : β = .one) (N : ℕ) (hN : 0 < N)
    (r : Fin k) (i j : Fin N) (hij : i < j) :
    (∫ ω, (W.X N r ω i j).re ^ 2 ∂μ) = (N : ℝ)⁻¹ ∧
    (∫ ω, (W.X N r ω i j).im ^ 2 ∂μ) = 0 ∧
    (∫ ω, (W.X N r ω i j).re * (W.X N r ω i j).im ∂μ) = 0 := by
  have him : ∀ ω, (W.X N r ω i j).im = 0 := fun ω => W.real_entries hβ N r ω i j
  have heq : ∀ ω, (W.X N r ω i j).re ^ 2 = ‖W.X N r ω i j‖ ^ 2 := by
    intro ω
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, him, pow_two]
  constructor
  · simp_rw [heq]
    exact W.variance N hN r i j hij
  · simp [him]

/-- Hermitian symmetry forces diagonal entries to be real in both classes. -/
theorem diagonal_im_eq_zero (N : ℕ) (r : Fin k) (ω : Ω) (i : Fin N) :
    (W.X N r ω i i).im = 0 := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i i).im) (W.hermitian N r ω)
  simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
  linarith

/-- The actual dimensionless diagonal variance in (3.28). -/
def diagonalVarianceProfile (N : ℕ) (r : Fin k) (i : Fin N) : ℝ :=
  (N : ℝ) * ∫ ω, ‖W.X N r ω i i‖ ^ 2 ∂μ

/-- This profile is nonnegative because it is a second moment. -/
theorem diagonalVarianceProfile_nonneg (N : ℕ) (r : Fin k) (i : Fin N) :
    0 ≤ W.diagonalVarianceProfile N r i := by
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))

/-- The diagonal coordinate has exactly the variance used in the profile
correction of the deterministic covariance formulas. -/
theorem diagonal_coordinate_variance (N : ℕ) (hN : 0 < N) (r : Fin k) (i : Fin N) :
    (∫ ω, (W.X N r ω i i).re ^ 2 ∂μ) = W.diagonalVarianceProfile N r i / N := by
  have heq : ∀ ω, (W.X N r ω i i).re ^ 2 = ‖W.X N r ω i i‖ ^ 2 := by
    intro ω
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, W.diagonal_im_eq_zero, pow_two]
  simp_rw [heq]
  unfold diagonalVarianceProfile
  have hN' : (N : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hN)
  field_simp

/-- The Wigner diagonal-moment assumption gives a bound uniform in all
dimensions, input labels, and diagonal coordinates. -/
theorem diagonalVarianceProfile_uniform_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 0 < N → ∀ r i, W.diagonalVarianceProfile N r i ≤ C := by
  obtain ⟨C, hC, hb⟩ := W.diagonal_bound
  refine ⟨C, hC, ?_⟩
  intro N hN r i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := mul_le_mul_of_nonneg_left (hb N hN r i) hN'.le
  unfold diagonalVarianceProfile
  simpa only [mul_div_cancel₀ _ (ne_of_gt hN')] using h

end WignerInput

end PolynomialWigner
