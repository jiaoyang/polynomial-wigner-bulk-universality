import PolynomialWigner.OffDiagonalQuadraticHighMoments
import PolynomialWigner.DiagonalQuadraticHighMoments
import PolynomialWigner.QuadraticVariance

/-! All-order concentration for full centered complex quadratic forms.
The proof combines diagonal centered squares with exact finite decoupling of
off-diagonal terms. No quadratic-form concentration assumption is used. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centeredQuadraticForm_diagonal_offDiagonal (X : ι → Ω → ℂ)
    (A : Matrix ι ι ℂ) (ω : Ω) :
    centeredQuadraticForm (μ := μ) X A ω =
      (∑ i, A i i * diagonalFluctuation (μ := μ) X i ω) +
      offDiagonalSum (fun i j => A i j * (X i ω * star (X j ω))) := by
  have he (i : ι) : (∑ j, A i j * (X i ω * star (X j ω))) =
      A i i * (X i ω * star (X i ω)) +
        ∑ j, if i = j then 0 else A i j * (X i ω * star (X j ω)) := by
    have hs : (∑ j, if i = j then A i j * (X i ω * star (X j ω)) else 0) =
        A i i * (X i ω * star (X i ω)) := by simp
    rw [← hs,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  unfold centeredQuadraticForm offDiagonalSum
  simp_rw [he,Finset.sum_add_distrib]
  have hd : (∑ i, A i i * diagonalFluctuation (μ := μ) X i ω) =
      (∑ i, A i i * (X i ω * star (X i ω))) -
        ∑ i, A i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diagonalFluctuation,Complex.ofReal_sub,mul_sub]
    rw [Complex.sq_norm,← Complex.mul_conj]
    rfl
  rw [hd]
  ring

theorem measurable_centeredQuadraticForm (X : ι → Ω → ℂ)
    (hX : ∀ i, Measurable (X i)) (A : Matrix ι ι ℂ) :
    Measurable (centeredQuadraticForm (μ := μ) X A) := by
  apply Measurable.sub _ measurable_const
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact ((hX i).mul ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX j))).const_mul _

/-- Explicit universal combinatorial constant, depending only on moment order. -/
def quadraticHighMomentFactor (q : ℕ) : ℝ :=
  2 ^ (q+q-1) *
    (2 ^ (q+q) * ((((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) +
      4 ^ (q+q) * ((((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) ^ 2)

theorem quadraticHighMomentFactor_nonneg (q : ℕ) : 0 ≤ quadraticHighMomentFactor q := by
  unfold quadraticHighMomentFactor
  positivity

/-- The full all-order quadratic bound at Hilbert--Schmidt coefficient scale.
The moment hypothesis is exactly on the original independent complex entries. -/
theorem centeredQuadraticForm_high_moment (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hInt : ∀ i r, r ≤ 2*(q+q) → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ 2*(q+q) → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (A : Matrix ι ι ℂ) :
    Integrable (fun ω => ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ (q+q)) μ ∧
      (∫ ω, ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ (q+q) ∂μ) ≤
        quadraticHighMomentFactor q * B ^ (2*(q+q)) *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q := by
  let D (ω : Ω) := ∑ i, A i i * diagonalFluctuation (μ := μ) X i ω
  let O (ω : Ω) := offDiagonalSum (fun i j => A i j * (X i ω * star (X j ω)))
  have hd := diagonalQuadratic_high_moment q hq X hX hi hInt B hB hm (fun i => A i i)
  have ho := offDiagonalQuadratic_high_moment q hq X hX hi hzero
    (fun i r hr => hInt i r (by omega)) B hB (fun i r hr => hm i r (by omega)) A
  have hpoint (ω : Ω) : ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ (q+q) ≤
      2 ^ (q+q-1) * (‖D ω‖ ^ (q+q) + ‖O ω‖ ^ (q+q)) := by
    rw [centeredQuadraticForm_diagonal_offDiagonal]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
      (add_pow_le (norm_nonneg _) (norm_nonneg _) _)
  have hrInt : Integrable (fun ω => 2 ^ (q+q-1) * (‖D ω‖ ^ (q+q) + ‖O ω‖ ^ (q+q))) μ :=
    (hd.1.add ho.1).const_mul _
  have hQInt : Integrable (fun ω => ‖centeredQuadraticForm (μ := μ) X A ω‖ ^ (q+q)) μ := by
    apply hrInt.mono' ((measurable_centeredQuadraticForm X hX A).norm.pow_const _).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact hpoint ω)
  have hdiag : (∑ i, ‖A i i‖ ^ 2) ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A i j‖) (Finset.mem_univ i)
  have hd' := hd.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hdiag q) (by positivity))
  refine ⟨hQInt,?_⟩
  calc
    _ ≤ ∫ ω, 2 ^ (q+q-1) * (‖D ω‖ ^ (q+q) + ‖O ω‖ ^ (q+q)) ∂μ :=
      integral_mono hQInt hrInt hpoint
    _ = 2 ^ (q+q-1) * ((∫ ω, ‖D ω‖ ^ (q+q) ∂μ) + ∫ ω, ‖O ω‖ ^ (q+q) ∂μ) := by
      rw [integral_const_mul,integral_add hd.1 ho.1]
    _ ≤ 2 ^ (q+q-1) *
        (((2 * B ^ 2) ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q +
        4 ^ (q+q) * (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) ^ 2 *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q) :=
      mul_le_mul_of_nonneg_left (add_le_add hd' ho.2) (by positivity)
    _ = _ := by
      have hp : (B ^ (q+q)) ^ 2 = B ^ (2*(q+q)) := by rw [← pow_mul]; congr 1 <;> omega
      simp only [mul_pow,← pow_mul,quadraticHighMomentFactor]
      rw [show (q+q)*2 = 2*(q+q) by omega]
      ring

end PolynomialWigner
