import PolynomialWigner.MesoscopicOverlap

/-! Equation (4.43): the actual quadratic overlap coefficients have diagonal
first-order and off-diagonal second-order errors in the simultaneous overlap
maximum. All constants involve only the fixed internal coefficient matrices. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- A concrete fixed bound for the variance-trace bilinear form in the
entrywise internal matrix norm. -/
def varianceTraceBound (K : ι → Matrix α α ℂ) : ℝ :=
  (Fintype.card α:ℝ)^2 * ‖(varianceMap K).toContinuousLinearMap‖

theorem varianceTraceBound_nonneg (K : ι → Matrix α α ℂ) : 0≤varianceTraceBound K := by
  unfold varianceTraceBound
  positivity

/-- The trace pairing is bounded by the square of the fixed internal dimension. -/
theorem norm_trace_mul_entrywise_le (A B : Matrix α α ℂ) :
    ‖Matrix.trace (A*B)‖≤(Fintype.card α:ℝ)^2*‖A‖*‖B‖ := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : α, ∑ j : α, ‖A‖*‖B‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Both contraction channels are controlled by the same fixed bilinear norm. -/
theorem norm_variance_trace_le (K : ι → Matrix α α ℂ) (A B : Matrix α α ℂ) :
    ‖Matrix.trace (varianceMap K A*B)‖≤varianceTraceBound K*‖A‖*‖B‖ := by
  apply (norm_trace_mul_entrywise_le _ _).trans
  calc
    _ ≤ (Fintype.card α:ℝ)^2*(‖(varianceMap K).toContinuousLinearMap‖*‖A‖)*‖B‖ := by
      gcongr
      exact (varianceMap K).toContinuousLinearMap.le_opNorm A
    _ = _ := by unfold varianceTraceBound; ring

/-- Quadratic variation around a fixed density matrix has the exact
first-order-plus-second-order error bound. -/
theorem variance_trace_diagonal_difference_le (K : ι → Matrix α α ℂ)
    (A Q : Matrix α α ℂ) {ε : ℝ} (hε : 0≤ε) (hAQ : ‖A-Q‖≤ε) :
    ‖Matrix.trace (varianceMap K A*A)-Matrix.trace (varianceMap K Q*Q)‖ ≤
      varianceTraceBound K*ε*(ε+2*‖Q‖) := by
  have he : Matrix.trace (varianceMap K A*A)-Matrix.trace (varianceMap K Q*Q) =
      Matrix.trace (varianceMap K (A-Q)*A)+Matrix.trace (varianceMap K Q*(A-Q)) := by
    simp only [map_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_variance_trace_le K _ _) (norm_variance_trace_le K _ _)).trans
  have hnA : ‖A‖≤ε+‖Q‖ := by
    calc
      _ ≤ ‖A-Q‖+‖Q‖ := by simpa only [sub_add_cancel] using norm_add_le (A-Q) Q
      _ ≤ _ := add_le_add_right hAQ _
  have hC := varianceTraceBound_nonneg K
  calc
    _ ≤ varianceTraceBound K*ε*(ε+‖Q‖)+varianceTraceBound K*‖Q‖*ε := by gcongr
    _ = _ := by ring

/-- The leading diagonal coefficient is the literal density contraction,
with its required scalar normalization. -/
theorem variance_trace_density_coefficient (K : ι → Matrix α α ℂ)
    (P : Matrix α α ℂ) (σ : ℂ) :
    Matrix.trace (varianceMap K (σ⁻¹ • P)*(σ⁻¹ • P)) =
      Matrix.trace (varianceMap K P*P)/σ^2 := by
  simp only [map_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  simp only [div_eq_mul_inv,inv_pow]
  ring

variable {N : ℕ}

/-- The diagonal inner-window coefficient in (4.43). -/
theorem overlap_diagonal_coefficient_approximation (K : ι → Matrix α α ℂ)
    (x : Fin N → ℝ) (η : ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (P : Matrix α α ℂ) (a₀ : α) (i : Fin N) (hi : |x i|≤η) :
    let ε := mesoscopicOverlapMaximum x η V P a₀
    ‖Matrix.trace (varianceMap K (physicalOverlap V i i)*physicalOverlap V i i)-
      Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2‖ ≤
      varianceTraceBound K*ε*(ε+2*‖(P a₀ a₀)⁻¹ • P‖) := by
  dsimp only
  rw [← variance_trace_density_coefficient]
  apply variance_trace_diagonal_difference_le K _ _ (NNReal.coe_nonneg _)
  simpa using physicalOverlap_le_mesoscopicMaximum x η V P a₀ i i hi hi

/-- For bounded overlap error the diagonal estimate is linear, with a
constant independent of the physical matrix size and spectral labels. -/
theorem overlap_diagonal_coefficient_approximation_linear (K : ι → Matrix α α ℂ)
    (x : Fin N → ℝ) (η : ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (P : Matrix α α ℂ) (a₀ : α) (i : Fin N) (hi : |x i|≤η)
    (hε : mesoscopicOverlapMaximum x η V P a₀≤1) :
    ‖Matrix.trace (varianceMap K (physicalOverlap V i i)*physicalOverlap V i i)-
      Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2‖ ≤
      (varianceTraceBound K*(1+2*‖(P a₀ a₀)⁻¹ • P‖))*mesoscopicOverlapMaximum x η V P a₀ := by
  apply (overlap_diagonal_coefficient_approximation K x η V P a₀ i hi).trans
  have hC := varianceTraceBound_nonneg K
  have he : 0≤mesoscopicOverlapMaximum x η V P a₀ := NNReal.coe_nonneg _
  calc
    _ ≤ varianceTraceBound K*mesoscopicOverlapMaximum x η V P a₀*(1+2*‖(P a₀ a₀)⁻¹ • P‖) := by gcongr
    _ = _ := by ring

/-- Both the same-orientation and reversed-orientation off-diagonal
coefficients in (4.43) have a second-order overlap error. -/
theorem overlap_offdiagonal_coefficients_bound (K : ι → Matrix α α ℂ)
    (x : Fin N → ℝ) (η : ℝ) (V : Matrix (α × Fin N) (Fin N) ℂ)
    (P : Matrix α α ℂ) (a₀ : α) (i j : Fin N) (hij : i≠j) (hi : |x i|≤η) (hj : |x j|≤η) :
    let ε := mesoscopicOverlapMaximum x η V P a₀
    ‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V i j)‖≤varianceTraceBound K*ε^2 ∧
    ‖Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V j i)‖≤varianceTraceBound K*ε^2 := by
  dsimp only
  have h1 : ‖physicalOverlap V i j‖≤mesoscopicOverlapMaximum x η V P a₀ := by
    simpa [hij] using physicalOverlap_le_mesoscopicMaximum x η V P a₀ i j hi hj
  have h2 : ‖physicalOverlap V j i‖≤mesoscopicOverlapMaximum x η V P a₀ := by
    simpa [Ne.symm hij] using physicalOverlap_le_mesoscopicMaximum x η V P a₀ j i hj hi
  have hC := varianceTraceBound_nonneg K
  have he : 0≤mesoscopicOverlapMaximum x η V P a₀ := NNReal.coe_nonneg _
  constructor
  · apply (norm_variance_trace_le K _ _).trans
    nlinarith [mul_le_mul h1 h1 (norm_nonneg _) he]
  · apply (norm_variance_trace_le K _ _).trans
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) he]

end PolynomialWigner
