import PolynomialWigner.RandomQuadraticVariance
import PolynomialWigner.QuadraticHighMoments
import PolynomialWigner.WignerQuadraticHighMoments

/-! All-order random-coefficient quadratic concentration. The coefficient
object is independent of the entry vector, as actual minors are. Tonelli
proves moment bounds before any integrability is assumed. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
local instance randomHighMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Genuine high-moment freezing for independent random coefficient matrices. -/
theorem independent_random_quadratic_high_lintegral_bound (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hInt : ∀ i r, r ≤ 2*(q+q) → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ 2*(q+q) → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (v : ℝ) (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v)
    (A : Ω → Matrix ι ι ℂ) (hA : Measurable A)
    (hXA : IndepFun (fun ω i => X i ω) A μ) :
    (∫⁻ ω, ENNReal.ofReal (‖quadraticKernel v (fun i => X i ω) (A ω)‖ ^ (q+q)) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (quadraticHighMomentFactor q * B ^ (2*(q+q)) *
        coefficientSquareSum (A ω) ^ q) ∂μ := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  apply lintegral_independent_kernel_le (fun ω i => X i ω) A
    (measurable_pi_lambda _ hX) hA hXA
    (fun p => ENNReal.ofReal (‖quadraticKernel v p.1 p.2‖ ^ (q+q)))
    (ENNReal.measurable_ofReal.comp ((measurable_quadraticKernel v).norm.pow_const _))
    (fun A => ENNReal.ofReal (quadraticHighMomentFactor q * B ^ (2*(q+q)) * coefficientSquareSum A ^ q))
    (ENNReal.measurable_ofReal.comp ((measurable_coefficientSquareSum.pow_const _).const_mul _))
  intro T
  simp_rw [quadraticKernel_eq_centered X v hv]
  have h := centeredQuadraticForm_high_moment q hq X hX hi hzero hInt B hB hm T
  rw [← ofReal_integral_eq_lintegral_ofReal h.1
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal h.2

/-- The actual fluctuation divided by its realized Hilbert--Schmidt scale.
Division by zero is zero, and then the coefficient matrix itself is zero. -/
def normalizedQuadraticKernel (n : ℕ) (v : ℝ) (x : ι → ℂ) (A : Matrix ι ι ℂ) : ℂ :=
  (n : ℂ) * quadraticKernel v x A / (Real.sqrt (coefficientSquareSum A) : ℂ)

theorem measurable_normalizedQuadraticKernel (n : ℕ) (v : ℝ) :
    Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => normalizedQuadraticKernel n v p.1 p.2) := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  apply Measurable.div ((measurable_quadraticKernel v).const_mul _)
  exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    (measurable_coefficientSquareSum.comp measurable_snd))

namespace WignerInput
variable {k N : ℕ} {β : Beta} (W : WignerInput k β Ω μ)

/-- Frozen normalized quadratic forms have uniform moments at every order,
including zero coefficient matrices. -/
theorem offDiagonalRow_normalized_kernel_high_moment (q : ℕ) (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) :
    Integrable (fun ω => ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
      (fun a => W.offDiagonalRow i a ω) A‖ ^ (q+q)) μ ∧
      (∫ ω, ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
        (fun a => W.offDiagonalRow i a ω) A‖ ^ (q+q) ∂μ) ≤ W.quadraticHighMomentConstant q := by
  letI : LinearOrder (Fin k × Fin N) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let S := coefficientSquareSum A
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hN : 0 < ((N+1 : ℕ) : ℝ) := by positivity
  by_cases hS0 : S = 0
  · simp only [normalizedQuadraticKernel,show coefficientSquareSum A = 0 from hS0,Real.sqrt_zero,
      Complex.ofReal_zero,div_zero,norm_zero]
    by_cases hq : q = 0
    · subst q
      simpa using And.intro (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ) (W.quadraticHighMomentConstant_ge_one 0)
    · simp only [zero_pow (show q+q ≠ 0 by omega),integrable_zero,integral_zero,true_and]
      exact W.quadraticHighMomentConstant_nonneg q
  have hR : 0 < Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hS0))
  have hσ : 0 < Real.sqrt S / ((N+1 : ℕ) : ℝ) := div_pos hR hN
  have hcoef : (∑ a, ∑ b, ‖A a b‖ ^ 2) ≤ ((N+1 : ℕ) : ℝ) ^ 2 *
      (Real.sqrt S / ((N+1 : ℕ) : ℝ)) ^ 2 := by
    rw [div_pow,Real.sq_sqrt hS]
    dsimp only [S,coefficientSquareSum]
    field_simp
  have h := W.offDiagonalRow_normalized_quadratic_high_moment q i A _ hσ hcoef
  have he (ω : Ω) : ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
      (fun a => W.offDiagonalRow i a ω) A‖ =
      |‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ /
        (Real.sqrt S / ((N+1 : ℕ) : ℝ))| := by
    rw [normalizedQuadraticKernel,quadraticKernel_eq_centered _ _ (W.offDiagonalRow_variance i),
      norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hσ.le)]
    field_simp
    ring
  simpa only [he] using h

/-- Random coefficient matrices independent of the original row retain
uniform high moments after normalization by their realized coefficient norm. -/
theorem independent_random_row_normalized_quadratic_high_moment (q : ℕ) (i : Fin (N+1))
    (A : Ω → Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) (hA : Measurable A)
    (hXA : IndepFun (fun ω a => W.offDiagonalRow i a ω) A μ) :
    Integrable (fun ω => ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
      (fun a => W.offDiagonalRow i a ω) (A ω)‖ ^ (q+q)) μ ∧
      (∫ ω, ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
        (fun a => W.offDiagonalRow i a ω) (A ω)‖ ^ (q+q) ∂μ) ≤ W.quadraticHighMomentConstant q := by
  have hlin := lintegral_independent_kernel_le (fun ω a => W.offDiagonalRow i a ω) A
    (measurable_pi_lambda _ (fun _ => W.measurable_entry _ _ _ _)) hA hXA
    (fun p => ENNReal.ofReal (‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹) p.1 p.2‖ ^ (q+q)))
    (ENNReal.measurable_ofReal.comp ((measurable_normalizedQuadraticKernel _ _).norm.pow_const _))
    (fun _ => ENNReal.ofReal (W.quadraticHighMomentConstant q)) measurable_const (by
      intro T
      have ht := W.offDiagonalRow_normalized_kernel_high_moment q i T
      rw [← ofReal_integral_eq_lintegral_ofReal ht.1
        (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal ht.2)
  simp only [lintegral_const,measure_univ,mul_one] at hlin
  have hmeas : Measurable (fun ω => ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
      (fun a => W.offDiagonalRow i a ω) (A ω)‖ ^ (q+q)) :=
    ((measurable_normalizedQuadraticKernel _ _).comp
      ((measurable_pi_lambda _ (fun _ => W.measurable_entry _ _ _ _)).prodMk hA)).norm.pow_const _
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hInt,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (W.quadraticHighMomentConstant_nonneg q)).mp hlin

/-- Independent random coefficients need no deterministic size bound for the
normalized quadratic fluctuation to be stochastically dominated by one. -/
theorem independent_random_row_normalized_quadratic_stochasticallyDominated
    (i : (N : ℕ) → Fin (N+1))
    (A : (N : ℕ) → Ω → Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ)
    (hA : ∀ N, Measurable (A N))
    (hXA : ∀ N, IndepFun (fun ω a => W.offDiagonalRow (i N) a ω) (A N) μ) :
    StochasticallyDominated μ
      (fun N ω => ‖normalizedQuadraticKernel (N+1) (((N+1 : ℕ) : ℝ)⁻¹)
        (fun a => W.offDiagonalRow (i N) a ω) (A N ω)‖) (fun _ => 1) := by
  apply stochasticallyDominated_of_even_moments _ _ (Filter.Eventually.of_forall (fun _ => zero_lt_one))
  intro q
  refine ⟨W.quadraticHighMomentConstant q,W.quadraticHighMomentConstant_nonneg q,?_⟩
  exact Filter.Eventually.of_forall (fun N => by
    simpa only [div_one,abs_of_nonneg (norm_nonneg _),two_mul] using
      W.independent_random_row_normalized_quadratic_high_moment q (i N) (A N) (hA N) (hXA N))

end WignerInput
end PolynomialWigner
