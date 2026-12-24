import PolynomialWigner.EntryCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact complex moments of independent centered variables. These calculations
supply the deterministic-coefficient concentration inputs for Schur-complement
self-consistency; no concentration bound is assumed. -/
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Complex product moments factor under independence, via the actual product
law and Fubini. No independence of real and imaginary coordinates is used. -/
theorem integral_mul_complex_of_indep {X Y : Ω → ℂ}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) :
    (∫ ω, X ω * Y ω ∂μ) = (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  letI := isProbabilityMeasure_map (μ := μ) hX.aemeasurable
  letI := isProbabilityMeasure_map (μ := μ) hY.aemeasurable
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp h
  have hi := integral_map (hX.prodMk hY).aemeasurable
    ((measurable_fst.mul measurable_snd).aestronglyMeasurable :
      AEStronglyMeasurable (fun p : ℂ × ℂ => p.1 * p.2) (μ.map (fun ω => (X ω, Y ω))))
  calc
    (∫ ω, X ω * Y ω ∂μ) = ∫ p : ℂ × ℂ, p.1 * p.2 ∂μ.map (fun ω => (X ω, Y ω)) := hi.symm
    _ = (∫ x : ℂ, x ∂μ.map X) * ∫ y : ℂ, y ∂μ.map Y := by
      rw [hm]
      exact integral_prod_mul (fun x : ℂ => x) (fun y : ℂ => y)
    _ = _ := by
      exact congrArg₂ (· * ·)
        (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable)
        (integral_map hY.aemeasurable measurable_id.aestronglyMeasurable)

omit [IsProbabilityMeasure μ] in
/-- The product of two square-integrable complex variables is integrable. -/
theorem integrable_complex_product_of_second_moments {X Y : Ω → ℂ}
    (hX : Measurable X) (hY : Measurable Y)
    (hX₂ : Integrable (fun ω => ‖X ω‖ ^ 2) μ)
    (hY₂ : Integrable (fun ω => ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω => X ω * Y ω) μ := by
  exact ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mpr hX₂).integrable_mul
    ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mpr hY₂)

section Family
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (X : ι → Ω → ℂ) (hX : ∀ i, Measurable (X i))
  (h₂ : ∀ i, Integrable (fun ω => ‖X i ω‖ ^ 2) μ)
  (hi : iIndepFun X μ) (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)

omit [Fintype ι] in
include hX hi hzero in
/-- The exact covariance matrix of an independent centered complex family is
diagonal, including non-circular individual distributions. -/
theorem integral_independent_star_product (i j : ι) :
    (∫ ω, X i ω * star (X j ω) ∂μ) =
      if i = j then ((∫ ω, ‖X i ω‖ ^ 2 ∂μ : ℝ) : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    calc
      (∫ ω, X i ω * star (X i ω) ∂μ) = ∫ ω, ((‖X i ω‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro ω
        dsimp only
        rw [Complex.sq_norm]
        exact Complex.mul_conj _
      _ = _ := integral_complex_ofReal
  · rw [if_neg hij]
    have hm := integral_mul_complex_of_indep (hX i)
      ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX j))
      ((hi.indepFun hij).comp measurable_id (continuous_star.measurable : Measurable (star : ℂ → ℂ)))
    simpa [Function.comp_def, hzero i] using hm

include hX h₂ hi hzero in
/-- The expected quadratic form is its variance-weighted diagonal trace. -/
theorem integral_independent_quadratic_form (A : Matrix ι ι ℂ) :
    (∫ ω, ∑ i, ∑ j, A i j * (X i ω * star (X j ω)) ∂μ) =
      ∑ i, A i i * ((∫ ω, ‖X i ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  have hp (i j : ι) : Integrable (fun ω => X i ω * star (X j ω)) μ :=
    integrable_complex_product_of_second_moments (hX i) ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX j)) (h₂ i) (by simpa using h₂ j)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hp i j).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (hp i j).const_mul _)]
  simp_rw [integral_const_mul, integral_independent_star_product X hX hi hzero]
  simp

include hX h₂ hi hzero in
/-- Exact weighted second moment: independence removes all off-diagonal terms. -/
theorem integral_sq_norm_independent_sum (a : ι → ℂ) :
    (∫ ω, ‖∑ i, a i * X i ω‖ ^ 2 ∂μ) =
      ∑ i, ‖a i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have he (ω : Ω) :
      ((‖∑ i, a i * X i ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (a i * star (a j)) * (X i ω * star (X j ω)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (a i * X i ω) * (star (a j) * star (X j ω)) = _
    ring
  have hi' := integral_independent_quadratic_form X hX h₂ hi hzero
    (fun i j => a i * star (a j))
  rw [show (fun ω => ∑ i, ∑ j, (a i * star (a j)) * (X i ω * star (X j ω))) =
    (fun ω => ((‖∑ i, a i * X i ω‖ ^ 2 : ℝ) : ℂ)) from (funext he).symm,
    integral_complex_ofReal] at hi'
  have hr := congrArg Complex.re hi'
  simpa [Complex.mul_re, Complex.mul_conj, Complex.sq_norm] using hr

omit [IsProbabilityMeasure μ] [DecidableEq ι] in
include hX h₂ in
/-- The weighted sum has an integrable squared norm, proved using finite L² sums. -/
theorem integrable_sq_norm_sum (a : ι → ℂ) :
    Integrable (fun ω => ‖∑ i, a i * X i ω‖ ^ 2) μ := by
  have hf (i : ι) : MemLp (X i) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hX i).aestronglyMeasurable).mpr (h₂ i)
  have hs := memLp_finset_sum (μ := μ) Finset.univ (fun i _ => (hf i).const_mul (a i))
  exact (memLp_two_iff_integrable_sq_norm hs.aestronglyMeasurable).mp hs

include hX h₂ hi hzero in
/-- A genuine probability bound for independent weighted sums, with their
exact variance. This second-moment estimate is a prerequisite, not the
high-moment local law. -/
theorem independent_sum_second_moment_tail (a : ι → ℂ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i, a i * X i ω‖} ≤
      (∑ i, ‖a i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ) / t ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => ‖∑ i, a i * X i ω‖ ^ 2)
    (ae_of_all μ (fun _ => sq_nonneg _)) (integrable_sq_norm_sum X hX h₂ a) (t ^ 2)
  have he : {ω | t ^ 2 ≤ ‖∑ i, a i * X i ω‖ ^ 2} =
      {ω | t ≤ ‖∑ i, a i * X i ω‖} := by
    ext ω
    exact sq_le_sq₀ ht.le (norm_nonneg _)
  rw [he, integral_sq_norm_independent_sum X hX h₂ hi hzero a] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by simpa [mul_comm] using hm)

include hX h₂ in
/-- The same exact second-moment identity only needs orthogonality. This
allows dependent quadratic monomials whose cross moments vanish. -/
theorem integral_sq_norm_sum_of_orthogonal
    (horth : ∀ i j, i ≠ j → (∫ ω, X i ω * star (X j ω) ∂μ) = 0)
    (a : ι → ℂ) :
    (∫ ω, ‖∑ i, a i * X i ω‖ ^ 2 ∂μ) =
      ∑ i, ‖a i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hp (i j : ι) : Integrable (fun ω => X i ω * star (X j ω)) μ :=
    integrable_complex_product_of_second_moments (hX i)
      ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (hX j))
      (h₂ i) (by simpa using h₂ j)
  have he (ω : Ω) : ((‖∑ i, a i * X i ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (a i * star (a j)) * (X i ω * star (X j ω)) := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change (a i * X i ω) * (star (a j) * star (X j ω)) = _
    ring
  have hc : ((∫ ω, ‖∑ i, a i * X i ω‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ i, a i * star (a i) * ((∫ ω, ‖X i ω‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [he]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hp i j).const_mul _))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => (hp i j).const_mul _)]
    simp only [integral_const_mul]
    rw [Finset.sum_eq_single i]
    · congr 1
      have hnorm (ω : Ω) : X i ω * star (X i ω) = ((‖X i ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.sq_norm]; exact Complex.mul_conj _
      simp_rw [hnorm]
      exact integral_complex_ofReal
    · intro j _ hji
      rw [horth i j (Ne.symm hji), mul_zero]
    · simp
  have hr := congrArg Complex.re hc
  simpa [Complex.mul_re, Complex.mul_conj, Complex.sq_norm] using hr

end Family
end PolynomialWigner
