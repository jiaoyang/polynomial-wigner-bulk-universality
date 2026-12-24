import PolynomialWigner.IndependentLinearHighMoments
import PolynomialWigner.WignerRowMoments
import PolynomialWigner.EntryCumulant
import PolynomialWigner.Stochastic

/-! All-order linear-form concentration derived from the actual Wigner input.
The constants are uniform in the row, matrix size, and coefficient array. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- One finite constant controls all entry moments up to the specified order. -/
def entryMomentBase (n : ℕ) : ℝ :=
  1 + ∑ r ∈ Finset.range (n+1), W.entryMomentConstant r

theorem entryMomentBase_ge_one (n : ℕ) : 1 ≤ W.entryMomentBase n := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun r _ => W.entryMomentConstant_nonneg r))

theorem entryMomentConstant_le_base {r n : ℕ} (hr : r ≤ n) :
    W.entryMomentConstant r ≤ W.entryMomentBase n := by
  exact (Finset.single_le_sum (fun t _ => W.entryMomentConstant_nonneg t)
    (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one)

theorem entry_moment_le_base (n r N : ℕ) (hN : 0 < N) (hr : r ≤ n)
    (a : Fin k) (i j : Fin N) :
    (∫ ω, ‖W.X N a ω i j‖ ^ r ∂μ) ≤
      (W.entryMomentBase n * (Real.sqrt N)⁻¹) ^ r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  calc
    _ ≤ (Real.sqrt N)⁻¹ ^ r * W.entryMomentConstant r := W.scaled_entry_moment_le r N hN a i j
    _ ≤ (Real.sqrt N)⁻¹ ^ r * W.entryMomentBase n ^ r :=
      mul_le_mul_of_nonneg_left
        ((W.entryMomentConstant_le_base hr).trans (le_self_pow₀ (W.entryMomentBase_ge_one n) hr0))
        (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
    _ = _ := by rw [mul_pow]; ring

/-- A genuine dimension-independent constant for every even linear-form moment. -/
def linearMomentConstant (q : ℕ) : ℝ :=
  W.entryMomentBase (q+q) ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1

theorem linearMomentConstant_nonneg (q : ℕ) : 0 ≤ W.linearMomentConstant q := by
  exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _)) _)
    (Nat.cast_nonneg _)) (Real.exp_pos _).le

/-- The high moments of an actual Wigner row linear form have the natural
N⁻q times coefficient-square-sum-to-q scale. -/
theorem offDiagonalRow_linear_high_moment (q : ℕ) (i : Fin (N+1))
    (a : Fin k × Fin N → ℂ) :
    (∫ ω, ‖∑ j, a j * W.offDiagonalRow i j ω‖ ^ (q+q) ∂μ) ≤
      W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q * (∑ j, ‖a j‖ ^ 2) ^ q := by
  have h := integral_even_pow_independent_sum_le q (W.offDiagonalRow i)
    (fun _ => W.measurable_entry _ _ _ _) (W.independent_offDiagonalRow i)
    (fun _ => W.centered _ _ _ _) (fun _ r _ => W.moment_integrable _ _ _ _ r)
    (W.entryMomentBase (q+q) * (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹)
    (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one _))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun j r hr => W.entry_moment_le_base (q+q) r (N+1) (Nat.succ_pos _) hr j.1 i (i.succAbove j.2)) a
  have hp : (Real.sqrt ((N+1 : ℕ) : ℝ))⁻¹ ^ (q+q) = (((N+1 : ℕ) : ℝ)⁻¹) ^ q := by
    rw [show q+q = 2*q by omega,pow_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [mul_pow,hp,linearMomentConstant,mul_assoc,mul_left_comm,mul_comm] using h

/-- Every even power occurring in the preceding bound is genuinely integrable. -/
theorem offDiagonalRow_linear_high_moment_integrable (q : ℕ) (i : Fin (N+1))
    (a : Fin k × Fin N → ℂ) :
    Integrable (fun ω => ‖∑ j, a j * W.offDiagonalRow i j ω‖ ^ (q+q)) μ :=
  integrable_even_pow_independent_sum q (W.offDiagonalRow i)
    (fun _ => W.measurable_entry _ _ _ _) (W.independent_offDiagonalRow i)
    (fun _ r _ => W.moment_integrable _ _ _ _ r) a

/-- A quantitative all-order tail estimate, obtained from the original entry
assumptions without assuming a local-law event. -/
theorem offDiagonalRow_linear_high_moment_tail (q : ℕ) (i : Fin (N+1))
    (a : Fin k × Fin N → ℂ) {t : ℝ} (ht : 0 < t) :
    μ {ω | t < ‖∑ j, a j * W.offDiagonalRow i j ω‖} ≤
      ENNReal.ofReal ((W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q *
        (∑ j, ‖a j‖ ^ 2) ^ q) / t ^ (q+q)) := by
  have h := measure_abs_gt_le_moment (μ := μ)
    (fun ω => ‖∑ j, a j * W.offDiagonalRow i j ω‖) (q+q) ht
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using
      W.offDiagonalRow_linear_high_moment_integrable q i a)
  simp only [abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (W.offDiagonalRow_linear_high_moment q i a) (pow_nonneg ht.le _)))

/-- Normalization by any deterministic envelope of the row variance has
uniform moments of every even order. -/
theorem offDiagonalRow_normalized_linear_high_moment (q : ℕ) (i : Fin (N+1))
    (a : Fin k × Fin N → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (ha : (∑ j, ‖a j‖ ^ 2) ≤ ((N+1 : ℕ) : ℝ) * σ ^ 2) :
    Integrable (fun ω => |‖∑ j, a j * W.offDiagonalRow i j ω‖ / σ| ^ (q+q)) μ ∧
      (∫ ω, |‖∑ j, a j * W.offDiagonalRow i j ω‖ / σ| ^ (q+q) ∂μ) ≤
        W.linearMomentConstant q := by
  have he (ω : Ω) : |‖∑ j, a j * W.offDiagonalRow i j ω‖ / σ| ^ (q+q) =
      ‖∑ j, a j * W.offDiagonalRow i j ω‖ ^ (q+q) / σ ^ (q+q) := by
    rw [abs_div,abs_of_nonneg (norm_nonneg _),abs_of_pos hσ,div_pow]
  simp_rw [he]
  refine ⟨(W.offDiagonalRow_linear_high_moment_integrable q i a).div_const _,?_⟩
  rw [integral_div]
  apply (div_le_iff₀ (pow_pos hσ _)).mpr
  calc
    _ ≤ W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q *
        (∑ j, ‖a j‖ ^ 2) ^ q := W.offDiagonalRow_linear_high_moment q i a
    _ ≤ W.linearMomentConstant q * (((N+1 : ℕ) : ℝ)⁻¹) ^ q *
        (((N+1 : ℕ) : ℝ) * σ ^ 2) ^ q := by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ha q)
      exact mul_nonneg (W.linearMomentConstant_nonneg q)
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
    _ = W.linearMomentConstant q * σ ^ (q+q) := by
      have hN : ((N+1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc : (((N+1 : ℕ) : ℝ)⁻¹) ^ q * ((N+1 : ℕ) : ℝ) ^ q = 1 := by
        rw [← mul_pow,inv_mul_cancel₀ hN,one_pow]
      rw [mul_pow,← pow_mul,show 2*q = q+q by omega]
      calc
        _ = W.linearMomentConstant q *
            ((((N+1 : ℕ) : ℝ)⁻¹) ^ q * ((N+1 : ℕ) : ℝ) ^ q) * σ ^ (q+q) := by ring
        _ = _ := by rw [hc,mul_one]

/-- The usual stochastic domination estimate for a Wigner row linear form,
proved from its original independence and uniform entry moments. Coefficients
may depend on N; their natural variance only has to be bounded by the proposed
positive deterministic scale. -/
theorem offDiagonalRow_linear_stochasticallyDominated
    (i : (N : ℕ) → Fin (N+1)) (a : (N : ℕ) → Fin k × Fin N → ℂ)
    (σ : ℕ → ℝ) (hσ : ∀ᶠ N in atTop, 0 < σ N)
    (ha : ∀ᶠ N in atTop, (∑ j, ‖a N j‖ ^ 2) ≤ ((N+1 : ℕ) : ℝ) * σ N ^ 2) :
    StochasticallyDominated μ
      (fun N ω => ‖∑ j, a N j * W.offDiagonalRow (i N) j ω‖) σ := by
  apply stochasticallyDominated_of_even_moments _ _ hσ
  intro q
  refine ⟨W.linearMomentConstant q,W.linearMomentConstant_nonneg q,?_⟩
  filter_upwards [hσ,ha] with N hσN haN
  simpa only [two_mul] using
    W.offDiagonalRow_normalized_linear_high_moment q (i N) (a N) (σ N) hσN haN

end WignerInput
end PolynomialWigner
