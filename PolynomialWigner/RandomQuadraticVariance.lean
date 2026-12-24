import PolynomialWigner.QuadraticVariance
import PolynomialWigner.IndependentKernelConditioning

/-! Quadratic concentration with independent random coefficients, proved by
actual product-law freezing and Tonelli. No coefficient integrability is
assumed before the nonnegative variance estimate. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
local instance randomQuadraticMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def quadraticKernel (v : ℝ) (x : ι → ℂ) (A : Matrix ι ι ℂ) : ℂ :=
  (∑ i, ∑ j, A i j * (x i * star (x j))) - (v : ℂ) * Matrix.trace A

def coefficientSquareSum (A : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem measurable_quadraticKernel (v : ℝ) :
    Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => quadraticKernel v p.1 p.2) := by
  unfold quadraticKernel Matrix.trace Matrix.diag
  apply Measurable.sub
  · apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    have ha : Measurable (fun p : (ι → ℂ) × Matrix ι ι ℂ => p.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact ha.mul (((measurable_pi_apply i).comp measurable_fst).mul
      (continuous_star.measurable.comp ((measurable_pi_apply j).comp measurable_fst)))
  · apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_coefficientSquareSum : Measurable (coefficientSquareSum (ι := ι)) := by
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  have hm : Measurable (fun A : Matrix ι ι ℂ => A i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hm.norm.pow_const 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem quadraticKernel_eq_centered (X : ι → Ω → ℂ) (v : ℝ)
    (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v) (A : Matrix ι ι ℂ) (ω : Ω) :
    quadraticKernel v (fun i => X i ω) A = centeredQuadraticForm (μ := μ) X A ω := by
  unfold quadraticKernel centeredQuadraticForm
  simp_rw [hv]
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

/-- Nonnegative second-moment bound for a quadratic form whose coefficients
are random but independent of the entire entry family. -/
theorem independent_random_quadratic_lintegral_bound
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
    (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v C : ℝ) (hC : 1 ≤ C)
    (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v)
    (hfour : ∀ i, (∫ ω, ‖X i ω‖ ^ 4 ∂μ) ≤ C * v ^ 2)
    (A : Ω → Matrix ι ι ℂ) (hA : Measurable A)
    (hXA : IndepFun (fun ω i => X i ω) A μ) :
    (∫⁻ ω, ENNReal.ofReal (‖quadraticKernel v (fun i => X i ω) (A ω)‖ ^ 2) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (3*C*v^2*coefficientSquareSum (A ω)) ∂μ := by
  apply lintegral_independent_kernel_le (fun ω i => X i ω) A
    (measurable_pi_lambda _ hX) hA hXA
    (fun p => ENNReal.ofReal (‖quadraticKernel v p.1 p.2‖ ^ 2))
    (ENNReal.measurable_ofReal.comp ((measurable_quadraticKernel v).norm.pow_const 2))
    (fun A => ENNReal.ofReal (3*C*v^2*coefficientSquareSum A))
    (ENNReal.measurable_ofReal.comp (measurable_coefficientSquareSum.const_mul _))
  intro B
  simp_rw [quadraticKernel_eq_centered X v hv]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (centeredQuadraticForm_integrable_sq X hX h₄ B) (ae_of_all μ (fun _ => sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal
    (integral_sq_centeredQuadraticForm_uniform_le X hX h₂ h₄ hi hzero v C hC hv hfour B)

/-- Probability estimate after freezing independent random coefficients.
Writing it in nonnegative extended form requires no prior integrability. -/
theorem independent_random_quadratic_tail
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
    (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
    (h₄ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 4) μ)
    (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v C : ℝ) (hC : 1 ≤ C)
    (hv : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) = v)
    (hfour : ∀ i, (∫ ω, ‖X i ω‖ ^ 4 ∂μ) ≤ C * v ^ 2)
    (A : Ω → Matrix ι ι ℂ) (hA : Measurable A)
    (hXA : IndepFun (fun ω i => X i ω) A μ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ 2) * μ {ω | t ≤ ‖quadraticKernel v (fun i => X i ω) (A ω)‖} ≤
      ∫⁻ ω, ENNReal.ofReal (3*C*v^2*coefficientSquareSum (A ω)) ∂μ := by
  have hm : Measurable (fun ω => ENNReal.ofReal
      (‖quadraticKernel v (fun i => X i ω) (A ω)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((measurable_quadraticKernel v).comp
      ((measurable_pi_lambda _ hX).prodMk hA)).norm.pow_const 2)
  have hh := mul_meas_ge_le_lintegral (μ := μ) hm (ENNReal.ofReal (t ^ 2))
  have he : {ω | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal
      (‖quadraticKernel v (fun i => X i ω) (A ω)‖ ^ 2)} =
      {ω | t ≤ ‖quadraticKernel v (fun i => X i ω) (A ω)‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
    exact sq_le_sq₀ ht.le (norm_nonneg _)
  rw [he] at hh
  exact hh.trans (independent_random_quadratic_lintegral_bound X hX h₂ h₄ hi hzero
    v C hC hv hfour A hA hXA)

end PolynomialWigner
