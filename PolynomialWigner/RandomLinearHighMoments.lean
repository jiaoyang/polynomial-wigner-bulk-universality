import PolynomialWigner.WignerLinearHighMoments
import PolynomialWigner.IndependentKernelConditioning
import PolynomialWigner.UniformHighMomentEvents

/-! Linear-form concentration with genuine independent random coefficients.
These are the leave-one-out sources in off-diagonal Schur resolvent identities. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι]

def linearCoefficientEnergy (a : ι → ℂ) : ℝ := ∑ i, ‖a i‖^2

def linearKernel (x a : ι → ℂ) : ℂ := ∑ i, a i*x i

def normalizedLinearKernel (n : ℕ) (x a : ι → ℂ) : ℂ :=
  (Real.sqrt (n : ℝ) : ℂ)*linearKernel x a/(Real.sqrt (linearCoefficientEnergy a) : ℂ)

theorem linearCoefficientEnergy_nonneg (a : ι → ℂ) : 0 ≤ linearCoefficientEnergy a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem measurable_linearCoefficientEnergy : Measurable (@linearCoefficientEnergy ι _) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply i).norm.pow_const _

theorem measurable_linearKernel : Measurable (fun p : (ι → ℂ) × (ι → ℂ) => linearKernel p.1 p.2) := by
  apply Finset.measurable_sum
  intro i _
  exact ((measurable_pi_apply i).comp measurable_snd).mul
    ((measurable_pi_apply i).comp measurable_fst)

theorem measurable_normalizedLinearKernel (n : ℕ) :
    Measurable (fun p : (ι → ℂ) × (ι → ℂ) => normalizedLinearKernel n p.1 p.2) := by
  apply Measurable.div (measurable_linearKernel.const_mul _)
  exact Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    (measurable_linearCoefficientEnergy.comp measurable_snd))

theorem linearKernel_eq_zero_of_energy_zero (x a : ι → ℂ) (h : linearCoefficientEnergy a=0) :
    linearKernel x a=0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi : ‖a i‖^2 ≤ linearCoefficientEnergy a :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖a j‖) (Finset.mem_univ i)
  rw [h] at hi
  have hz : a i=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
  rw [hz,zero_mul]

theorem norm_linearKernel_eq_scale_normalized (n : ℕ) (hn : 0<n) (x a : ι → ℂ) :
    ‖linearKernel x a‖ = Real.sqrt (linearCoefficientEnergy a)/Real.sqrt (n : ℝ)*
      ‖normalizedLinearKernel n x a‖ := by
  by_cases h : linearCoefficientEnergy a=0
  · simp [h,linearKernel_eq_zero_of_energy_zero x a h]
  have hs : 0<Real.sqrt (linearCoefficientEnergy a) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (linearCoefficientEnergy_nonneg a) (Ne.symm h))
  have hn' : 0<Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [normalizedLinearKernel,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos hn']
  field_simp
  ring

namespace WignerInput
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- All normalized frozen row-linear moments are uniform in the coefficient vector. -/
theorem offDiagonalRow_normalized_linear_kernel_high_moment (q : ℕ) (i : Fin (N+1))
    (a : Fin k × Fin N → ℂ) :
    Integrable (fun ω => ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) a‖^(q+q)) μ ∧
      (∫ ω, ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) a‖^(q+q) ∂μ) ≤
        W.linearMomentConstant q := by
  let S := linearCoefficientEnergy a
  have hS : 0 ≤ S := linearCoefficientEnergy_nonneg a
  have hN : 0 < ((N+1 : ℕ) : ℝ) := by positivity
  by_cases hS0 : S=0
  · simp only [normalizedLinearKernel,show linearCoefficientEnergy a=0 from hS0,
      Real.sqrt_zero,Complex.ofReal_zero,div_zero,norm_zero]
    by_cases hq : q=0
    · subst q
      constructor
      · simpa using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ)
      · simpa [linearMomentConstant] using (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1))
    · simp only [zero_pow (show q+q≠0 by omega),integrable_zero,integral_zero,true_and]
      exact W.linearMomentConstant_nonneg q
  have hR : 0<Real.sqrt S := Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hS0))
  have hσ : 0<Real.sqrt S/Real.sqrt ((N+1 : ℕ) : ℝ) := div_pos hR (Real.sqrt_pos.mpr hN)
  have hcoef : (∑ b, ‖a b‖^2) ≤ ((N+1 : ℕ) : ℝ)*
      (Real.sqrt S/Real.sqrt ((N+1 : ℕ) : ℝ))^2 := by
    rw [div_pow,Real.sq_sqrt hS,Real.sq_sqrt hN.le]
    dsimp only [S,linearCoefficientEnergy]
    field_simp
  have h := W.offDiagonalRow_normalized_linear_high_moment q i a _ hσ hcoef
  have he (ω : Ω) : ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) a‖ =
      |‖∑ b, a b*W.offDiagonalRow i b ω‖/(Real.sqrt S/Real.sqrt ((N+1 : ℕ) : ℝ))| := by
    rw [normalizedLinearKernel,linearKernel,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hR,abs_of_pos (Real.sqrt_pos.mpr hN),
      abs_of_nonneg (div_nonneg (norm_nonneg _) hσ.le)]
    field_simp
    ring
  simpa only [he] using h

/-- Tonelli proves the all-order bound for independent random coefficients,
without imposing a deterministic upper bound on their realized norm. -/
theorem independent_random_row_normalized_linear_high_moment (q : ℕ) (i : Fin (N+1))
    (a : Ω → (Fin k × Fin N → ℂ)) (ha : Measurable a)
    (hXa : IndepFun (fun ω b => W.offDiagonalRow i b ω) a μ) :
    Integrable (fun ω => ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) (a ω)‖^(q+q)) μ ∧
      (∫ ω, ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) (a ω)‖^(q+q) ∂μ) ≤
        W.linearMomentConstant q := by
  have hlin := lintegral_independent_kernel_le (fun ω b => W.offDiagonalRow i b ω) a
    (measurable_pi_lambda _ (fun _ => W.measurable_entry _ _ _ _)) ha hXa
    (fun p => ENNReal.ofReal (‖normalizedLinearKernel (N+1) p.1 p.2‖^(q+q)))
    (ENNReal.measurable_ofReal.comp ((measurable_normalizedLinearKernel _).norm.pow_const _))
    (fun _ => ENNReal.ofReal (W.linearMomentConstant q)) measurable_const (by
      intro T
      have ht := W.offDiagonalRow_normalized_linear_kernel_high_moment q i T
      rw [← ofReal_integral_eq_lintegral_ofReal ht.1
        (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal ht.2)
  simp only [lintegral_const,measure_univ,mul_one] at hlin
  have hmeas : Measurable (fun ω =>
      ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow i b ω) (a ω)‖^(q+q)) :=
    ((measurable_normalizedLinearKernel _).comp
      ((measurable_pi_lambda _ (fun _ => W.measurable_entry _ _ _ _)).prodMk ha)).norm.pow_const _
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hInt,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all μ (fun _ => pow_nonneg (norm_nonneg _) _))] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (W.linearMomentConstant_nonneg q)).mp hlin

/-- Simultaneous actual random-linear concentration on any polynomial-size family. -/
theorem independent_random_row_linear_uniform_event
    (τ : ℕ → Type*) [∀ N, Fintype (τ N)]
    (i : (N : ℕ) → τ N → Fin (N+1))
    (a : (N : ℕ) → τ N → Ω → (Fin k × Fin N → ℂ))
    (ha : ∀ N t, Measurable (a N t))
    (hXa : ∀ N t, IndepFun (fun ω b => W.offDiagonalRow (i N t) b ω) (a N t) μ)
    (b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hcard : ∀ᶠ N in atTop, (Fintype.card (τ N) : ℝ) ≤ K*(N : ℝ)^b)
    (ε D : ℝ) (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃ t : τ N, (N : ℝ)^ε*Real.sqrt (linearCoefficientEnergy (a N t ω))/Real.sqrt ((N+1 : ℕ) : ℝ) <
        ‖linearKernel (fun b => W.offDiagonalRow (i N t) b ω) (a N t ω)‖} ≤ ENNReal.ofReal ((N : ℝ)^(-D)) := by
  have h := uniform_high_moment_event τ
    (fun N t ω => ‖normalizedLinearKernel (N+1) (fun b => W.offDiagonalRow (i N t) b ω) (a N t ω)‖)
    b K hK hcard (by
      intro q
      refine ⟨W.linearMomentConstant q,W.linearMomentConstant_nonneg q,?_⟩
      exact Filter.Eventually.of_forall (fun N t => by
        simpa only [abs_of_nonneg (norm_nonneg _),two_mul] using
          W.independent_random_row_normalized_linear_high_moment q (i N t) (a N t) (ha N t) (hXa N t))) ε D hε hD
  filter_upwards [h] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨t,ht⟩
  refine ⟨t,?_⟩
  rw [abs_of_nonneg (norm_nonneg _)]
  rw [norm_linearKernel_eq_scale_normalized (N+1) (Nat.succ_pos _)] at ht
  have he : (N : ℝ)^ε*Real.sqrt (linearCoefficientEnergy (a N t ω))/Real.sqrt ((N+1 : ℕ) : ℝ) =
      (Real.sqrt (linearCoefficientEnergy (a N t ω))/Real.sqrt ((N+1 : ℕ) : ℝ))*(N : ℝ)^ε := by ring
  rw [he] at ht
  exact lt_of_mul_lt_mul_left ht (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end WignerInput
end PolynomialWigner
