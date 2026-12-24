import PolynomialWigner.IndependentMixedMoments

/-! The fourth-moment cancellations behind quadratic-form concentration.
The random variables remain genuinely complex; circular symmetry is not
assumed in the cancellation argument. -/
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [DecidableEq ι]

private theorem mixed_four_product (X : ι → ℂ) (i j k l : ι) :
    (∏ a ∈ ({i,j,k,l} : Finset ι),
      (X a ^ ((if a = i then 1 else 0) + (if a = l then 1 else 0)) *
        star (X a) ^ ((if a = j then 1 else 0) + (if a = k then 1 else 0)))) =
      X i * star (X j) * star (X k) * X l := by
  simp only [pow_add, pow_ite, pow_one, pow_zero, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_insert, Finset.mem_singleton,
    true_or, or_true, if_true]
  ring

/-- Singleton cancellation for the fourth mixed moment in the variance of
a quadratic form. The counting hypothesis is a finite, decidable condition. -/
theorem integral_four_product_zero_of_singleton
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0) (i j k l s : ι)
    (hs : s ∈ ({i,j,k,l} : Finset ι))
    (hcount : ((if s = i then 1 else 0) + (if s = l then 1 else 0)) +
      ((if s = j then 1 else 0) + (if s = k then 1 else 0)) = (1 : ℕ)) :
    (∫ ω, X i ω * star (X j ω) * star (X k ω) * X l ω ∂μ) = 0 := by
  have h := integral_mixed_monomial_eq_zero_of_singleton X hX hi hzero {i,j,k,l}
    (fun a => (if a=i then 1 else 0)+(if a=l then 1 else 0))
    (fun a => (if a=j then 1 else 0)+(if a=k then 1 else 0)) s hs hcount
  simpa only [mixed_four_product] using h

/-- Two off-diagonal quadratic monomials are orthogonal unless their
unordered pairs agree. This is the dimension-saving cancellation. -/
theorem integral_offDiagonal_pair_product_eq_zero
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0) (i j k l : ι)
    (hij : i ≠ j) (hkl : k ≠ l)
    (hparallel : ¬ (i=k ∧ j=l)) (hcrossed : ¬ (i=l ∧ j=k)) :
    (∫ ω, X i ω * star (X j ω) * star (X k ω) * X l ω ∂μ) = 0 := by
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun h => hparallel ⟨rfl,h⟩
    apply integral_four_product_zero_of_singleton X hX hi hzero i j i l j (by simp)
    simp [Ne.symm hij, hjl]
  · by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := fun h => hcrossed ⟨rfl,h⟩
      apply integral_four_product_zero_of_singleton X hX hi hzero i j k i j (by simp)
      simp [Ne.symm hij, hjk]
    · apply integral_four_product_zero_of_singleton X hX hi hzero i j k l i (by simp)
      simp [hij,hik,hil]

section UpperPairs
variable [Fintype ι] [LinearOrder ι]
  (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
  (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
  (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)

/-- One representative of each off-diagonal unordered pair. -/
abbrev UpperPair (ι : Type*) [LT ι] := {a : ι × ι // a.1 < a.2}

def upperPairVariable (a : UpperPair ι) (ω : Ω) : ℂ :=
  X a.1.1 ω * star (X a.1.2 ω)

include hX h₂ hi in
theorem upperPairVariable_integrable_sq (a : UpperPair ι) :
    Integrable (fun ω => ‖upperPairVariable X a ω‖ ^ 2) μ := by
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2) := measurable_norm.pow_const 2
  have hd := (hi.indepFun (ne_of_lt a.2)).comp hm hm
  have hh := hd.integrable_mul (h₂ a.1.1) (h₂ a.1.2)
  simpa only [upperPairVariable, norm_mul, norm_star, mul_pow] using hh

include hX h₂ hi in
theorem upperPairVariable_second_moment (a : UpperPair ι) :
    (∫ ω, ‖upperPairVariable X a ω‖ ^ 2 ∂μ) =
      (∫ ω, ‖X a.1.1 ω‖ ^ 2 ∂μ) * ∫ ω, ‖X a.1.2 ω‖ ^ 2 ∂μ := by
  have hm : Measurable (fun z : ℂ => ‖z‖ ^ 2) := measurable_norm.pow_const 2
  have hd := (hi.indepFun (ne_of_lt a.2)).comp hm hm
  have hh := hd.integral_mul_of_integrable (h₂ a.1.1) (h₂ a.1.2)
  simpa only [upperPairVariable, norm_mul, norm_star, mul_pow] using hh

include hX hi hzero in
theorem upperPairVariable_orthogonal (a b : UpperPair ι) (hab : a ≠ b) :
    (∫ ω, upperPairVariable X a ω * star (upperPairVariable X b ω) ∂μ) = 0 := by
  have hparallel : ¬ (a.1.1=b.1.1 ∧ a.1.2=b.1.2) := by
    rintro ⟨h1,h2⟩
    exact hab (Subtype.ext (Prod.ext h1 h2))
  have hcrossed : ¬ (a.1.1=b.1.2 ∧ a.1.2=b.1.1) := by
    rintro ⟨h1,h2⟩
    have ha := a.2
    rw [h1,h2] at ha
    exact (not_lt_of_ge (le_of_lt b.2)) ha
  have hh := integral_offDiagonal_pair_product_eq_zero X hX hi hzero
    a.1.1 a.1.2 b.1.1 b.1.2 (ne_of_lt a.2) (ne_of_lt b.2) hparallel hcrossed
  convert hh using 1
  congr 1
  funext ω
  simp only [upperPairVariable, star_mul, star_star]
  ring

include hX h₂ hi hzero in
/-- Exact off-diagonal quadratic variance for an oriented half of the matrix.
Independence cancels every cross term despite the dependence of pair variables. -/
theorem integral_sq_norm_upper_quadratic_form (a : UpperPair ι → ℂ) :
    (∫ ω, ‖∑ b, a b * upperPairVariable X b ω‖ ^ 2 ∂μ) =
      ∑ b, ‖a b‖ ^ 2 *
        ((∫ ω, ‖X b.1.1 ω‖ ^ 2 ∂μ) * ∫ ω, ‖X b.1.2 ω‖ ^ 2 ∂μ) := by
  rw [integral_sq_norm_sum_of_orthogonal (upperPairVariable X)
    (fun b => (hX b.1.1).mul
      ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX b.1.2)))
    (upperPairVariable_integrable_sq X hX h₂ hi)
    (upperPairVariable_orthogonal X hX hi hzero)]
  simp_rw [upperPairVariable_second_moment X hX h₂ hi]

include hX h₂ hi hzero in
/-- Second-moment concentration for a genuinely random quadratic form. -/
theorem upper_quadratic_form_tail (a : UpperPair ι → ℂ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ b, a b * upperPairVariable X b ω‖} ≤
      (∑ b, ‖a b‖ ^ 2 *
        ((∫ ω, ‖X b.1.1 ω‖ ^ 2 ∂μ) * ∫ ω, ‖X b.1.2 ω‖ ^ 2 ∂μ)) / t ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => ‖∑ b, a b * upperPairVariable X b ω‖ ^ 2)
    (ae_of_all μ (fun _ => sq_nonneg _))
    (integrable_sq_norm_sum (upperPairVariable X)
      (fun b => (hX b.1.1).mul
        ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX b.1.2)))
      (upperPairVariable_integrable_sq X hX h₂ hi) a) (t ^ 2)
  have he : {ω | t ^ 2 ≤ ‖∑ b, a b * upperPairVariable X b ω‖ ^ 2} =
      {ω | t ≤ ‖∑ b, a b * upperPairVariable X b ω‖} := by
    ext ω
    exact sq_le_sq₀ ht.le (norm_nonneg _)
  rw [he, integral_sq_norm_upper_quadratic_form X hX h₂ hi hzero a] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by simpa [mul_comm] using hm)

end UpperPairs
end PolynomialWigner
