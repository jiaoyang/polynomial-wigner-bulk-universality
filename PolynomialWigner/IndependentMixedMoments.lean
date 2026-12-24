import PolynomialWigner.IndependentComplexMoments

/-! Factorization and singleton cancellation for mixed complex moments.
These are the genuine probabilistic cancellations in high-moment expansions. -/
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type*} [DecidableEq ι]

/-- Factorization of every finite product of independent complex variables. -/
theorem integral_finset_prod_complex_of_independent
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset ι) :
    (∫ ω, ∏ i ∈ s, X i ω ∂μ) = ∏ i ∈ s, ∫ ω, X i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    have hd := (hi.indepFun_finset_prod_of_not_mem hX his).symm
    have hd' : IndepFun (X i) (fun ω => ∏ j ∈ s, X j ω) μ := by
      convert hd using 1
      funext ω
      simp only [Finset.prod_apply]
    have hm := integral_mul_complex_of_indep (hX i)
      (Finset.measurable_prod s (fun j _ => hX j)) hd'
    change (∫ ω, X i ω * ∏ j ∈ s, X j ω ∂μ) = _ at hm
    rw [hm, ih]

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
/-- Mixed powers of each entry remain independent across entry labels. -/
theorem independent_mixed_powers (X : ι → Ω → ℂ) (hi : iIndepFun X μ)
    (p q : ι → ℕ) :
    iIndepFun (fun i ω => X i ω ^ p i * star (X i ω) ^ q i) μ := by
  have hm (i : ι) : Measurable (fun z : ℂ => z ^ p i * star z ^ q i) :=
    (measurable_id.pow_const _).mul (continuous_star.measurable.pow_const _)
  exact hi.comp (fun i z => z ^ p i * star z ^ q i) hm

/-- The exact product formula for arbitrary mixed moments. -/
theorem integral_mixed_monomial (X : ι → Ω → ℂ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (s : Finset ι) (p q : ι → ℕ) :
    (∫ ω, ∏ i ∈ s, (X i ω ^ p i * star (X i ω) ^ q i) ∂μ) =
      ∏ i ∈ s, ∫ ω, X i ω ^ p i * star (X i ω) ^ q i ∂μ := by
  exact integral_finset_prod_complex_of_independent _
    (fun i => ((hX i).pow_const _).mul
      (((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX i)).pow_const _))
    (independent_mixed_powers X hi p q) s

/-- A centered variable appearing just once kills the whole mixed moment.
This is the singleton cancellation used at every moment order. -/
theorem integral_mixed_monomial_eq_zero_of_singleton
    (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (s : Finset ι) (p q : ι → ℕ) (j : ι) (hj : j ∈ s)
    (hpq : p j + q j = 1) :
    (∫ ω, ∏ i ∈ s, (X i ω ^ p i * star (X i ω) ^ q i) ∂μ) = 0 := by
  rw [integral_mixed_monomial X hX hi s p q]
  apply Finset.prod_eq_zero hj
  have hpq' : (p j = 1 ∧ q j = 0) ∨ (p j = 0 ∧ q j = 1) := by omega
  rcases hpq' with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · simp [hp,hq,hzero j]
  · simp only [hp,hq,pow_zero,pow_one,one_mul]
    change (∫ ω, conj (X j ω) ∂μ) = 0
    rw [integral_conj, hzero j, map_zero]

end PolynomialWigner
