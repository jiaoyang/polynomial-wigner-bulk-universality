import PolynomialWigner.WeightedSumMoments
import PolynomialWigner.IndependentKernelConditioning

/-! Dimension-independent high moments for bilinear forms in independent
families, obtained by genuine product-law conditioning and weighted Jensen. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The squared Euclidean size of all row linear forms has its natural
Hilbert--Schmidt coefficient moment bound. -/
theorem linearFormEnergy_high_moment (q : ℕ) (hq : 0 < q)
    (X : κ → Ω → ℂ) (hX : ∀ j, Measurable (X j)) (hi : iIndepFun X μ)
    (hzero : ∀ j, (∫ ω, X j ω ∂μ) = 0)
    (hmInt : ∀ j r, r ≤ q+q → Integrable (fun ω => ‖X j ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ j r, r ≤ q+q → (∫ ω, ‖X j ω‖ ^ r ∂μ) ≤ B ^ r)
    (A : ι → κ → ℂ) :
    Integrable (fun ω => (∑ i, ‖∑ j, A i j * X j ω‖ ^ 2) ^ q) μ ∧
      (∫ ω, (∑ i, ‖∑ j, A i j * X j ω‖ ^ 2) ^ q ∂μ) ≤
        (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) *
          (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q := by
  apply integral_pow_sum_nonneg_le q hq
    (fun i ω => ‖∑ j, A i j * X j ω‖ ^ 2)
    (fun i => (Finset.measurable_sum _ (fun j _ => (hX j).const_mul _)).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) (fun i => ∑ j, ‖A i j‖ ^ 2)
    (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  · intro i hi0 ω
    have ha0 : ∀ j, A i j = 0 := by
      intro j
      have hsq := Finset.single_le_sum (fun t _ => sq_nonneg ‖A i t‖) (Finset.mem_univ j)
      rw [hi0] at hsq
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])
    simp [ha0]
  · intro i
    simpa only [← pow_mul,two_mul] using
      integrable_even_pow_independent_sum q X hX hi hmInt (A i)
  · exact mul_nonneg (mul_nonneg (pow_nonneg hB _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  · intro i
    simpa only [← pow_mul,two_mul] using
      integral_even_pow_independent_sum_le q X hX hi hzero hmInt B hB hm (A i)

/-- A rectangular bilinear form, with no conjugation built into its definition. -/
def bilinearForm (A : ι → κ → ℂ) (x : ι → ℂ) (y : κ → ℂ) : ℂ :=
  ∑ i, (∑ j, A i j * y j) * x i

theorem measurable_bilinearForm (A : ι → κ → ℂ) :
    Measurable (fun p : (ι → ℂ) × (κ → ℂ) => bilinearForm A p.1 p.2) := by
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · apply Finset.measurable_sum
    intro j _
    exact ((measurable_pi_apply j).comp measurable_snd).const_mul _
  · exact (measurable_pi_apply i).comp measurable_fst

variable [DecidableEq ι]

/-- The actual product-law high-moment estimate for two independent centered
entry families. Both the integrability and the bound are proved. -/
theorem independent_bilinear_high_moment (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hXi : iIndepFun X μ)
    (hXzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hXInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (BX : ℝ) (hBX : 0 ≤ BX)
    (hXm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ BX ^ r)
    (Y : κ → Ω → ℂ) (hY : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y μ)
    (hYzero : ∀ j, (∫ ω, Y j ω ∂μ) = 0)
    (hYInt : ∀ j r, r ≤ q+q → Integrable (fun ω => ‖Y j ω‖ ^ r) μ)
    (BY : ℝ) (hBY : 0 ≤ BY)
    (hYm : ∀ j r, r ≤ q+q → (∫ ω, ‖Y j ω‖ ^ r ∂μ) ≤ BY ^ r)
    (hXY : IndepFun (fun ω i => X i ω) (fun ω j => Y j ω) μ)
    (A : ι → κ → ℂ) :
    Integrable (fun ω => ‖bilinearForm A (fun i => X i ω) (fun j => Y j ω)‖ ^ (q+q)) μ ∧
      (∫ ω, ‖bilinearForm A (fun i => X i ω) (fun j => Y j ω)‖ ^ (q+q) ∂μ) ≤
        (BX ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) *
        (BY ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) *
        (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ q := by
  let CX := BX ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1
  let CY := BY ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1
  have hCX : 0 ≤ CX := mul_nonneg (mul_nonneg (pow_nonneg hBX _) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  have henergy := linearFormEnergy_high_moment q hq Y hY hYi hYzero hYInt BY hBY hYm A
  have hmenergy : Measurable (fun y : κ → ℂ => (∑ i, ‖∑ j, A i j * y j‖ ^ 2) ^ q) := by
    apply Measurable.pow_const
    apply Finset.measurable_sum
    intro i _
    exact (Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).const_mul _)).norm.pow_const 2
  have hlin := lintegral_independent_kernel_le (fun ω i => X i ω) (fun ω j => Y j ω)
    (measurable_pi_lambda _ hX) (measurable_pi_lambda _ hY) hXY
    (fun p => ENNReal.ofReal (‖bilinearForm A p.1 p.2‖ ^ (q+q)))
    (ENNReal.measurable_ofReal.comp ((measurable_bilinearForm A).norm.pow_const _))
    (fun y => ENNReal.ofReal (CX * (∑ i, ‖∑ j, A i j * y j‖ ^ 2) ^ q))
    (ENNReal.measurable_ofReal.comp (hmenergy.const_mul _)) (by
      intro y
      dsimp only [bilinearForm]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_even_pow_independent_sum q X hX hXi hXInt (fun i => ∑ j, A i j * y j))
        (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal
        (integral_even_pow_independent_sum_le q X hX hXi hXzero hXInt BX hBX hXm _))
  rw [← ofReal_integral_eq_lintegral_ofReal (henergy.1.const_mul CX)
    (ae_of_all μ (fun _ => mul_nonneg hCX (pow_nonneg
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _))),integral_const_mul] at hlin
  have hfinal := hlin.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left henergy.2 hCX))
  have hmeas : Measurable (fun ω => ‖bilinearForm A (fun i => X i ω) (fun j => Y j ω)‖ ^ (q+q)) :=
    ((measurable_bilinearForm A).comp
      ((measurable_pi_lambda _ hX).prodMk (measurable_pi_lambda _ hY))).norm.pow_const _
  have hInt : Integrable (fun ω => ‖bilinearForm A (fun i => X i ω) (fun j => Y j ω)‖ ^ (q+q)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))).mp
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinal)
  refine ⟨hInt,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))] at hfinal
  have hh := (ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg hCX (mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hBY _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
      (pow_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) _)))).mp hfinal
  simpa only [CX,mul_assoc] using hh

end PolynomialWigner
