import PolynomialWigner.IndependentComplexMoments

/-! Diagonal quadratic fluctuations and their fourth-moment variance. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
  (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
  (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
  (hi : iIndepFun X μ)

/-- Centered squared moduli, as complex variables for the quadratic form. -/
def diagonalFluctuation (i : ι) (ω : Ω) : ℂ :=
  ((‖X i ω‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂μ : ℝ) : ℂ)

include hX in
theorem diagonalFluctuation_measurable (i : ι) :
    Measurable (diagonalFluctuation (μ := μ) X i) :=
  Complex.continuous_ofReal.measurable.comp (((hX i).norm.pow_const 2).sub measurable_const)

include h₂ in
theorem diagonalFluctuation_centered (i : ι) :
    (∫ ω, diagonalFluctuation (μ := μ) X i ω ∂μ) = 0 := by
  unfold diagonalFluctuation
  rw [integral_complex_ofReal, integral_sub (h₂ i) (integrable_const _), integral_const]
  simp

include hi in
theorem diagonalFluctuation_independent :
    iIndepFun (diagonalFluctuation (μ := μ) X) μ := by
  exact hi.comp
    (fun i z => ((‖z‖ ^ 2 - ∫ ω, ‖X i ω‖ ^ 2 ∂μ : ℝ) : ℂ))
    (fun _ => Complex.continuous_ofReal.measurable.comp
      ((measurable_norm.pow_const 2).sub measurable_const))

private theorem diagonalFluctuation_sq (i : ι) (ω : Ω) :
    ‖diagonalFluctuation (μ := μ) X i ω‖ ^ 2 =
      ‖X i ω‖ ^ 4 - (2 * ∫ ω', ‖X i ω'‖ ^ 2 ∂μ) * ‖X i ω‖ ^ 2 +
        (∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ 2 := by
  simp only [diagonalFluctuation, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

include h₂ h₄ in
theorem diagonalFluctuation_integrable_sq (i : ι) :
    Integrable (fun ω => ‖diagonalFluctuation (μ := μ) X i ω‖ ^ 2) μ := by
  simp_rw [diagonalFluctuation_sq]
  exact ((h₄ i).sub ((h₂ i).const_mul _)).add (integrable_const _)

include h₂ h₄ in
/-- Exact variance of the centered squared modulus. -/
theorem diagonalFluctuation_second_moment (i : ι) :
    (∫ ω, ‖diagonalFluctuation (μ := μ) X i ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖X i ω‖ ^ 4 ∂μ) - (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2 := by
  simp_rw [diagonalFluctuation_sq]
  have hprod : Integrable (fun ω => (2 * ∫ ω', ‖X i ω'‖ ^ 2 ∂μ) * ‖X i ω‖ ^ 2) μ :=
    (h₂ i).const_mul _
  have hsub : Integrable (fun ω => ‖X i ω‖ ^ 4 -
      (2 * ∫ ω', ‖X i ω'‖ ^ 2 ∂μ) * ‖X i ω‖ ^ 2) μ := (h₄ i).sub hprod
  rw [integral_add hsub (integrable_const ((∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ 2)),
    integral_sub (h₄ i) hprod, integral_const_mul, integral_const]
  simp
  ring

include hX h₂ h₄ hi in
/-- Independent diagonal fluctuations have an exact variance sum. -/
theorem integral_sq_norm_diagonal_quadratic_form (a : ι → ℂ) :
    (∫ ω, ‖∑ i, a i * diagonalFluctuation (μ := μ) X i ω‖ ^ 2 ∂μ) =
      ∑ i, ‖a i‖ ^ 2 * ((∫ ω, ‖X i ω‖ ^ 4 ∂μ) - (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ^ 2) := by
  rw [integral_sq_norm_independent_sum _ (diagonalFluctuation_measurable X hX)
    (diagonalFluctuation_integrable_sq X h₂ h₄) (diagonalFluctuation_independent X hi)
    (diagonalFluctuation_centered X h₂)]
  simp_rw [diagonalFluctuation_second_moment X h₂ h₄]

include hX h₂ h₄ hi in
/-- A useful upper bound requiring only the original fourth moments. -/
theorem integral_sq_norm_diagonal_quadratic_form_le (a : ι → ℂ) :
    (∫ ω, ‖∑ i, a i * diagonalFluctuation (μ := μ) X i ω‖ ^ 2 ∂μ) ≤
      ∑ i, ‖a i‖ ^ 2 * (∫ ω, ‖X i ω‖ ^ 4 ∂μ) := by
  rw [integral_sq_norm_diagonal_quadratic_form X hX h₂ h₄ hi]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))

end PolynomialWigner
