import PolynomialWigner.IndependentWordMoments
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact mixed-word expansion of even absolute moments of a linear form. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first half of an even moment is unstarred, the second half starred. -/
def evenMomentMarks (q : ℕ) (j : Fin (q+q)) : Bool :=
  Sum.elim (fun _ : Fin q => false) (fun _ : Fin q => true) (finSumFinEquiv.symm j)

@[simp] theorem conjugateChoice_sum (b : Bool) (a : ι → ℂ) :
    conjugateChoice b (∑ i, a i) = ∑ i, conjugateChoice b (a i) := by
  cases b <;> simp [conjugateChoice]

theorem sum_mixedWord {n : ℕ} (ε : Fin n → Bool) (a : ι → ℂ) :
    (∑ f : Fin n → ι, mixedWord f ε a) = ∏ j, conjugateChoice (ε j) (∑ i, a i) := by
  simp_rw [conjugateChoice_sum]
  exact (Fintype.prod_sum (fun j i => conjugateChoice (ε j) (a i))).symm

theorem prod_evenMomentMarks (q : ℕ) (z : ℂ) :
    (∏ j : Fin (q+q), conjugateChoice (evenMomentMarks q j) z) = z ^ q * star z ^ q := by
  rw [← Fintype.prod_equiv (finSumFinEquiv : Fin q ⊕ Fin q ≃ Fin (q+q))
    (fun j => conjugateChoice (Sum.elim (fun _ => false) (fun _ => true) j) z)
    (fun j => conjugateChoice (evenMomentMarks q j) z)
    (fun _ => by simp [evenMomentMarks])]
  simp [Fintype.prod_sum_type,conjugateChoice]

/-- The actual scalar absolute even power is a sum of mixed entry words. -/
theorem norm_even_pow_eq_sum_mixedWord (q : ℕ) (a : ι → ℂ) :
    ((‖∑ i, a i‖ ^ (q+q) : ℝ) : ℂ) =
      ∑ f : Fin (q+q) → ι, mixedWord f (evenMomentMarks q) a := by
  rw [sum_mixedWord,prod_evenMomentMarks]
  rw [← mul_pow]
  change _ = ((∑ i, a i) * starRingEnd ℂ (∑ i, a i)) ^ q
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast
  rw [← pow_mul]
  congr 1
  omega

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrability of an even absolute power follows from entry moments,
independence, and the exact finite mixed-word expansion. -/
theorem integrable_even_pow_independent_sum (q : ℕ)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hm : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (a : ι → ℂ) : Integrable (fun ω => ‖∑ i, a i * X i ω‖ ^ (q+q)) μ := by
  have hf (f : Fin (q+q) → ι) :
      Integrable (fun ω => mixedWord f (evenMomentMarks q) (fun i => a i * X i ω)) μ := by
    simp_rw [mixedWord_mul]
    exact (integrable_mixedWord X hX hi hm f (evenMomentMarks q)).const_mul _
  have hs := integrable_finset_sum (Finset.univ : Finset (Fin (q+q) → ι)) (fun f _ => hf f)
  simp_rw [← norm_even_pow_eq_sum_mixedWord] at hs
  simpa only [Complex.ofReal_re] using hs.re

/-- A dimension-independent even-moment estimate at coefficient square sum at
most one. The only probabilistic hypotheses are the entry moment bounds and
independence. -/
theorem integral_even_pow_independent_sum_normalized_le (q : ℕ)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hmInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (a : ι → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 ≤ 1) :
    (∫ ω, ‖∑ i, a i * X i ω‖ ^ (q+q) ∂μ) ≤
      B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1 := by
  have hf (f : Fin (q+q) → ι) :
      Integrable (fun ω => mixedWord f (evenMomentMarks q) (fun i => a i * X i ω)) μ := by
    simp_rw [mixedWord_mul]
    exact (integrable_mixedWord X hX hi hmInt f (evenMomentMarks q)).const_mul _
  have he : ((∫ ω, ‖∑ i, a i * X i ω‖ ^ (q+q) ∂μ : ℝ) : ℂ) =
      ∑ f : Fin (q+q) → ι, ∫ ω, mixedWord f (evenMomentMarks q) (fun i => a i * X i ω) ∂μ := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_even_pow_eq_sum_mixedWord]
    exact integral_finset_sum _ (fun f _ => hf f)
  calc
    _ = ‖((∫ ω, ‖∑ i, a i * X i ω‖ ^ (q+q) ∂μ : ℝ) : ℂ)‖ := by
      simp only [Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (integral_nonneg (fun _ => pow_nonneg (norm_nonneg _) _))]
    _ ≤ ∑ f : Fin (q+q) → ι, ‖∫ ω, mixedWord f (evenMomentMarks q)
        (fun i => a i * X i ω) ∂μ‖ := by
      rw [he]
      exact norm_sum_le _ _
    _ ≤ _ := sum_norm_integral_weighted_mixedWord_le X hX hi hzero B hB hm a ha _

end PolynomialWigner
