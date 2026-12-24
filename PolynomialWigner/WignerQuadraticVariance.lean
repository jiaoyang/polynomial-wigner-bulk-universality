import PolynomialWigner.QuadraticVariance
import PolynomialWigner.WignerRowMoments
import PolynomialWigner.EntryCumulant

/-! Correct-scale quadratic-form variance and Chebyshev concentration for
actual rows of the Wigner input. All constants come from Assumption 1.1. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A fixed normalized fourth-moment constant, uniform in dimension. -/
def quadraticVarianceConstant : ℝ := max (W.entryMomentConstant 4) 1

theorem quadraticVarianceConstant_ge_one : 1 ≤ W.quadraticVarianceConstant := le_max_right _ _

theorem offDiagonalRow_fourth_moment (i : Fin (N+1)) (a : Fin k × Fin N) :
    (∫ ω, ‖W.offDiagonalRow i a ω‖ ^ 4 ∂μ) ≤
      W.quadraticVarianceConstant * (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 := by
  have h := W.scaled_entry_moment_le 4 (N+1) (Nat.succ_pos _) a.1 i (i.succAbove a.2)
  have hpow : (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹ ^ 4 = (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hpow] at h
  exact h.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- Variance of every deterministic-coefficient row quadratic form is
bounded by the squared Hilbert--Schmidt coefficient norm divided by N². -/
theorem offDiagonalRow_quadratic_variance (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) :
    (∫ ω, ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ ^ 2 ∂μ) ≤
      3 * W.quadraticVarianceConstant * (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 *
        ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  letI : LinearOrder (Fin k × Fin N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact integral_sq_centeredQuadraticForm_uniform_le (W.offDiagonalRow i)
    (fun a => W.measurable_entry _ _ _ _) (fun a => W.moment_integrable _ _ _ _ 2)
    (fun a => W.moment_integrable _ _ _ _ 4) (W.independent_offDiagonalRow i)
    (fun a => W.centered _ _ _ _) _ _ W.quadraticVarianceConstant_ge_one
    (W.offDiagonalRow_variance i) (W.offDiagonalRow_fourth_moment i) A

/-- A genuine finite-N concentration estimate for the original Wigner row.
The high-moment upgrade and random-minor conditioning are separate tasks. -/
theorem offDiagonalRow_quadratic_tail (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖} ≤
      (3 * W.quadraticVarianceConstant * (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 *
        ∑ a, ∑ b, ‖A a b‖ ^ 2) / t ^ 2 := by
  letI : LinearOrder (Fin k × Fin N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  exact centeredQuadraticForm_variance_tail (W.offDiagonalRow i)
    (fun a => W.measurable_entry _ _ _ _) (fun a => W.moment_integrable _ _ _ _ 2)
    (fun a => W.moment_integrable _ _ _ _ 4) (W.independent_offDiagonalRow i)
    (fun a => W.centered _ _ _ _) _ _ W.quadraticVarianceConstant_ge_one
    (W.offDiagonalRow_variance i) (W.offDiagonalRow_fourth_moment i) A ht

end WignerInput
end PolynomialWigner
