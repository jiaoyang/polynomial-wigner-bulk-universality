import PolynomialWigner.LinearMomentExpansion

/-! All-order concentration of independent centered complex linear forms.
The coefficient scale is its square sum, with constants independent of the
number of entries. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The dimension-independent even-moment estimate at the natural coefficient
square-sum scale. -/
theorem integral_even_pow_independent_sum_le (q : ℕ)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hmInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (a : ι → ℂ) :
    (∫ ω, ‖∑ i, a i * X i ω‖ ^ (q+q) ∂μ) ≤
      B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1 * (∑ i, ‖a i‖ ^ 2) ^ q := by
  by_cases hq : q = 0
  · subst q
    simpa using (Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num))
  let S : ℝ := ∑ i, ‖a i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hS0 : S = 0
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      have hsq : ‖a i‖ ^ 2 ≤ S := Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ _)
      rw [hS0] at hsq
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
    simp [ha0,hq,show q+q ≠ 0 by omega]
  let R : ℝ := Real.sqrt S
  have hR : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hS0))
  have hR2 : R ^ 2 = S := Real.sq_sqrt hS
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let b : ι → ℂ := fun i => (R : ℂ)⁻¹ * a i
  have hb : ∑ i, ‖b i‖ ^ 2 ≤ 1 := by
    have he : (∑ i, ‖b i‖ ^ 2) = (R⁻¹)^2 * S := by
      simp only [b,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
      exact (Finset.mul_sum _ _ _).symm
    rw [he,← hR2,← mul_pow,inv_mul_cancel₀ hR.ne']
    norm_num
  have hnorm (ω : Ω) : ‖∑ i, a i * X i ω‖ ^ (q+q) =
      R ^ (q+q) * ‖∑ i, b i * X i ω‖ ^ (q+q) := by
    have he : (∑ i, a i * X i ω) = (R : ℂ) * ∑ i, b i * X i ω := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [b,← mul_assoc,hRc]
    rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  simp_rw [hnorm]
  rw [integral_const_mul]
  have hbnd := integral_even_pow_independent_sum_normalized_le q X hX hi hzero hmInt B hB hm b hb
  calc
    _ ≤ R ^ (q+q) * (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1) :=
      mul_le_mul_of_nonneg_left hbnd (pow_nonneg hR.le _)
    _ = _ := by
      have hRp : R ^ (q+q) = S ^ q := by rw [← hR2,← pow_mul]; congr 1 <;> omega
      rw [hRp]
      ring

/-- Markov's inequality at any even moment order, with the full coefficient
square-sum scale retained. -/
theorem independent_sum_high_moment_tail (q : ℕ) (hq : 0 < q)
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hmInt : ∀ i r, r ≤ q+q → Integrable (fun ω => ‖X i ω‖ ^ r) μ)
    (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ i r, r ≤ q+q → (∫ ω, ‖X i ω‖ ^ r ∂μ) ≤ B ^ r)
    (a : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i, a i * X i ω‖} ≤
      (B ^ (q+q) * (((q+q) ^ (q+q) : ℕ) : ℝ) * Real.exp 1 * (∑ i, ‖a i‖ ^ 2) ^ q) /
        t ^ (q+q) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (f := fun ω => ‖∑ i, a i * X i ω‖ ^ (q+q))
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))
    (integrable_even_pow_independent_sum q X hX hi hmInt a) (t ^ (q+q))
  have he : {ω | t ^ (q+q) ≤ ‖∑ i, a i * X i ω‖ ^ (q+q)} =
      {ω | t ≤ ‖∑ i, a i * X i ω‖} := by
    ext ω
    exact pow_le_pow_iff_left₀ ht.le (norm_nonneg _) (by omega)
  rw [he] at hmark
  exact (le_div_iff₀ (pow_pos ht _)).mpr (by
    simpa only [mul_comm] using hmark.trans
      (integral_even_pow_independent_sum_le q X hX hi hzero hmInt B hB hm a))

end PolynomialWigner
