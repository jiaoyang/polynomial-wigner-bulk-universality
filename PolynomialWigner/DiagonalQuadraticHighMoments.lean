import PolynomialWigner.IndependentLinearHighMoments
import PolynomialWigner.DiagonalQuadraticVariance

/-! All-order bounds for the centered diagonal part of a quadratic form. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A pointwise dominating polynomial for every centered squared-modulus power. -/
theorem diagonalFluctuation_pow_le (X : ι → Ω → ℂ) (i : ι) (r : ℕ) (ω : Ω) :
    ‖diagonalFluctuation (μ := μ) X i ω‖ ^ r ≤
      2 ^ (r-1) * (‖X i ω‖ ^ (2*r) + (∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ r) := by
  have hm : 0 ≤ ∫ ω', ‖X i ω'‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn : ‖diagonalFluctuation (μ := μ) X i ω‖ ≤
      ‖X i ω‖ ^ 2 + ∫ ω', ‖X i ω'‖ ^ 2 ∂μ := by
    simp only [diagonalFluctuation,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg hm])
  calc
    _ ≤ (‖X i ω‖ ^ 2 + ∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ r :=
      pow_le_pow_left₀ (norm_nonneg _) hn r
    _ ≤ _ := by simpa only [← pow_mul] using add_pow_le (sq_nonneg ‖X i ω‖) hm r

/-- The original moment of degree 2r proves integrability of the r-th
centered-square moment. -/
theorem diagonalFluctuation_integrable_pow (X : ι → Ω → ℂ)
    (hX : ∀ i, Measurable (X i)) (i : ι) (r : ℕ)
    (hInt : Integrable (fun ω => ‖X i ω‖ ^ (2*r)) μ) :
    Integrable (fun ω => ‖diagonalFluctuation (μ := μ) X i ω‖ ^ r) μ := by
  apply ((hInt.add (integrable_const _)).const_mul (2 ^ (r-1))).mono'
  · exact ((diagonalFluctuation_measurable X hX i).norm.pow_const r).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact diagonalFluctuation_pow_le X i r ω)

/-- Centering squared moduli preserves moment bounds, with explicit base
2 B². This uses only moments of the original complex variable. -/
theorem diagonalFluctuation_moment_le (X : ι → Ω → ℂ)
    (hX : ∀ i, Measurable (X i)) (i : ι) (r : ℕ)
    (hInt : Integrable (fun ω => ‖X i ω‖ ^ (2*r)) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (h₂ : (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ≤ B ^ 2)
    (hm : (∫ ω, ‖X i ω‖ ^ (2*r) ∂μ) ≤ B ^ (2*r)) :
    (∫ ω, ‖diagonalFluctuation (μ := μ) X i ω‖ ^ r ∂μ) ≤ (2 * B ^ 2) ^ r := by
  by_cases hr : r = 0
  · simp [hr]
  have hmean : 0 ≤ ∫ ω, ‖X i ω‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ ∫ ω, 2 ^ (r-1) * (‖X i ω‖ ^ (2*r) + (∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ r) ∂μ :=
      integral_mono (diagonalFluctuation_integrable_pow X hX i r hInt)
        ((hInt.add (integrable_const _)).const_mul _) (diagonalFluctuation_pow_le X i r)
    _ = 2 ^ (r-1) * ((∫ ω, ‖X i ω‖ ^ (2*r) ∂μ) + (∫ ω', ‖X i ω'‖ ^ 2 ∂μ) ^ r) := by
      rw [integral_const_mul,integral_add hInt (integrable_const _)]
      simp
    _ ≤ 2 ^ (r-1) * (B ^ (2*r) + (B ^ 2) ^ r) :=
      mul_le_mul_of_nonneg_left (add_le_add hm (pow_le_pow_left₀ hmean h₂ r)) (by positivity)
    _ = (2 * B ^ 2) ^ r := by
      rw [mul_pow,← pow_mul]
      have hh : 2 ^ (r-1) * (2 : ℝ) = 2 ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc
        _ = (2 ^ (r-1) * 2) * B ^ (2*r) := by ring
        _ = _ := by rw [hh]

/-- The diagonal quadratic form has all even moments at coefficient square
sum scale, by applying the independent linear-form theorem to centered squares. -/
theorem diagonalQuadratic_high_moment (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hInt : ∀ i r, r ≤ 2*(q+q) → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ 2*(q+q) → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (a : ι → ℂ) :
    Integrable (fun ω => ‖∑ i, a i * diagonalFluctuation (μ := μ) X i ω‖ ^ (q+q)) μ ∧
      (∫ ω, ‖∑ i, a i * diagonalFluctuation (μ := μ) X i ω‖ ^ (q+q) ∂μ) ≤
        ((2 * B ^ 2) ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) *
          (∑ i, ‖a i‖ ^ 2) ^ q := by
  have h₂ (i : ι) := hInt i 2 (by omega)
  have hYInt (i : ι) (r : ℕ) (hr : r ≤ q+q) :
      Integrable (fun ω => ‖diagonalFluctuation (μ := μ) X i ω‖ ^ r) μ :=
    diagonalFluctuation_integrable_pow X hX i r (hInt i (2*r) (by omega))
  have hYm (i : ι) (r : ℕ) (hr : r ≤ q+q) :
      (∫ ω, ‖diagonalFluctuation (μ := μ) X i ω‖ ^ r ∂μ) ≤ (2 * B ^ 2) ^ r :=
    diagonalFluctuation_moment_le X hX i r (hInt i (2*r) (by omega)) B hB
      (hm i 2 (by omega)) (hm i (2*r) (by omega))
  exact ⟨integrable_even_pow_independent_sum q _ (diagonalFluctuation_measurable X hX)
      (diagonalFluctuation_independent X hi) hYInt a,
    integral_even_pow_independent_sum_le q _ (diagonalFluctuation_measurable X hX)
      (diagonalFluctuation_independent X hi) (diagonalFluctuation_centered X h₂) hYInt
      (2 * B ^ 2) (by positivity) hYm a⟩

end PolynomialWigner
