import PolynomialWigner.QuadraticHighMoments
import PolynomialWigner.WignerLinearHighMoments

/-! All-order quadratic concentration for the original Wigner rows, including
stochastic domination at the Hilbert--Schmidt coefficient scale. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A fixed uniform quadratic moment constant, including moment order zero. -/
def quadraticHighMomentConstant (q : ℕ) : ℝ := max 1
  (quadraticHighMomentFactor q * W.entryMomentBase (2*(q+q)) ^ (2*(q+q)))

theorem quadraticHighMomentConstant_ge_one (q : ℕ) : 1 ≤ W.quadraticHighMomentConstant q := le_max_left _ _

theorem quadraticHighMomentConstant_nonneg (q : ℕ) : 0 ≤ W.quadraticHighMomentConstant q :=
  zero_le_one.trans (W.quadraticHighMomentConstant_ge_one q)

/-- A genuine all-order quadratic moment estimate for the Wigner row. It uses
only independence, centering, and the original uniform entry moment bounds. -/
theorem offDiagonalRow_quadratic_high_moment (q : ℕ) (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) :
    Integrable (fun ω => ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ ^ (q+q)) μ ∧
      (∫ ω, ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ ^ (q+q) ∂μ) ≤
        W.quadraticHighMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) *
          (∑ a, ∑ b, ‖A a b‖ ^ 2) ^ q := by
  by_cases hq : q = 0
  · subst q
    simpa only [zero_add,pow_zero,mul_one,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] using
      And.intro (integrable_const (1 : ℝ)) (W.quadraticHighMomentConstant_ge_one 0)
  have h := centeredQuadraticForm_high_moment q (Nat.pos_of_ne_zero hq)
    (W.offDiagonalRow i) (fun _ => W.measurable_entry _ _ _ _) (W.independent_offDiagonalRow i)
    (fun _ => W.centered _ _ _ _) (fun _ r _ => W.moment_integrable _ _ _ _ r)
    (W.entryMomentBase (2*(q+q)) * (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹)
    (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun j r hr => W.entry_moment_le_base (2*(q+q)) r (N+1) (Nat.succ_pos _) hr j.1 i (i.succAbove j.2)) A
  refine ⟨h.1,?_⟩
  have hp : (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹ ^ (2*(q+q)) = (((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) := by
    rw [pow_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply h.2.trans
  rw [mul_pow,hp,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _))
    (pow_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) _)

/-- Normalization by any positive deterministic envelope of the quadratic
variance scale has uniformly bounded moments of every order. -/
theorem offDiagonalRow_normalized_quadratic_high_moment (q : ℕ) (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) (σ : ℝ) (hσ : 0 < σ)
    (hA : (∑ a, ∑ b, ‖A a b‖ ^ 2) ≤ ((N+1 : ℕ) : ℝ) ^ 2 * σ ^ 2) :
    Integrable (fun ω => |‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ / σ| ^ (q+q)) μ ∧
      (∫ ω, |‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ / σ| ^ (q+q) ∂μ) ≤
        W.quadraticHighMomentConstant q := by
  have he (ω : Ω) : |‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ / σ| ^ (q+q) =
      ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow i) A ω‖ ^ (q+q) / σ ^ (q+q) := by
    rw [abs_div,abs_of_nonneg (norm_nonneg _),abs_of_pos hσ,div_pow]
  simp_rw [he]
  have h := W.offDiagonalRow_quadratic_high_moment q i A
  refine ⟨h.1.div_const _,?_⟩
  rw [integral_div]
  apply (div_le_iff₀ (pow_pos hσ _)).mpr
  calc
    _ ≤ W.quadraticHighMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) *
        (∑ a, ∑ b, ‖A a b‖ ^ 2) ^ q := h.2
    _ ≤ W.quadraticHighMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) *
        (((N+1 : ℕ) : ℝ) ^ 2 * σ ^ 2) ^ q := by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) hA q)
      exact mul_nonneg (W.quadraticHighMomentConstant_nonneg q)
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
    _ = W.quadraticHighMomentConstant q * σ ^ (q+q) := by
      have hN : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc : (((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) * ((N+1 : ℕ) : ℝ) ^ (q+q) = 1 := by
        rw [← mul_pow,inv_mul_cancel₀ hN,one_pow]
      rw [mul_pow,← pow_mul,← pow_mul,show 2*q = q+q by omega]
      calc
        _ = W.quadraticHighMomentConstant q *
            ((((N+1 : ℕ) : ℝ)⁻¹) ^ (q+q) * ((N+1 : ℕ) : ℝ) ^ (q+q)) * σ ^ (q+q) := by ring
        _ = _ := by rw [hc,mul_one]

/-- Actual quadratic-form stochastic domination derived from Assumption 1.1.
The proposed scale is any positive envelope of the Hilbert--Schmidt coefficient
norm divided by the matrix dimension. -/
theorem offDiagonalRow_quadratic_stochasticallyDominated
    (i : (N : ℕ) → Fin (N+1))
    (A : (N : ℕ) → Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ)
    (σ : ℕ → ℝ) (hσ : ∀ᶠ N in atTop, 0 < σ N)
    (hA : ∀ᶠ N in atTop, (∑ a, ∑ b, ‖A N a b‖ ^ 2) ≤ ((N+1 : ℕ) : ℝ) ^ 2 * σ N ^ 2) :
    StochasticallyDominated μ
      (fun N ω => ‖centeredQuadraticForm (μ := μ) (W.offDiagonalRow (i N)) (A N) ω‖) σ := by
  apply stochasticallyDominated_of_even_moments _ _ hσ
  intro q
  refine ⟨W.quadraticHighMomentConstant q,W.quadraticHighMomentConstant_nonneg q,?_⟩
  filter_upwards [hσ,hA] with N hσN hAN
  simpa only [two_mul] using
    W.offDiagonalRow_normalized_quadratic_high_moment q (i N) (A N) (σ N) hσN hAN

end WignerInput
end PolynomialWigner
