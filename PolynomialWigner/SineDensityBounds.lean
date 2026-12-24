import PolynomialWigner.JointSinePoissonBoundary
import PolynomialWigner.GaussianBulkLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi

/-! The sine determinant is a continuous, nonnegative density of every order.
Its weighted version defines a genuine finite measure on the full product space,
including the collision diagonals. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

def sineCorrelationDensity {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  (Matrix.det (fun i j => complexSineKernel (x i) (x j))).re

theorem continuous_sineCorrelationDensity (q : ℕ) :
    Continuous (@sineCorrelationDensity q) := by
  apply Complex.continuous_re.comp
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_complexSinc.comp
    ((Complex.continuous_ofReal.comp (continuous_apply i)).sub
      (Complex.continuous_ofReal.comp (continuous_apply j)))).div_const _

theorem norm_complexSineKernel_real_le (x y : ℝ) :
    ‖complexSineKernel x y‖ ≤ Real.pi⁻¹ := by
  by_cases h : x = y
  · subst y
    simp [abs_of_pos Real.pi_pos]
  rw [complexSineKernel_real_of_ne h, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr h)
  calc
    |Real.sin (x-y)| / (Real.pi * |x-y|) ≤ |x-y| / (Real.pi * |x-y|) :=
      div_le_div_of_nonneg_right Real.abs_sin_le_abs (by positivity)
    _ = Real.pi⁻¹ := by field_simp; ring

theorem norm_sineDeterminant_le {q : ℕ} (x : Fin q → ℝ) :
    ‖Matrix.det (fun i j => complexSineKernel (x i) (x j))‖ ≤
      (q.factorial : ℝ) * (Real.pi⁻¹)^q := by
  classical
  rw [Matrix.det_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin q), ‖Equiv.Perm.sign σ •
        ∏ i, complexSineKernel (x (σ i)) (x i)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin q), ∏ i, ‖complexSineKernel (x (σ i)) (x i)‖ := by
      simp only [norm_units_zsmul, norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin q), ∏ _i : Fin q, Real.pi⁻¹ := by
      apply Finset.sum_le_sum
      intro σ _
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => norm_complexSineKernel_real_le _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem sineCorrelationDensity_le {q : ℕ} (x : Fin q → ℝ) :
    sineCorrelationDensity x ≤ (q.factorial : ℝ) * (Real.pi⁻¹)^q :=
  (Complex.re_le_norm _).trans (norm_sineDeterminant_le x)

theorem sineCorrelationDensity_eq_zero_of_not_injective {q : ℕ}
    (x : Fin q → ℝ) (hx : ¬Function.Injective x) : sineCorrelationDensity x = 0 := by
  classical
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hx
  unfold sineCorrelationDensity
  rw [Matrix.det_zero_of_row_eq hne (by simp only [hij]), Complex.zero_re]

theorem sineCorrelationDensity_nonneg {q : ℕ} (x : Fin q → ℝ) :
    0 ≤ sineCorrelationDensity x := by
  classical
  by_cases hx : Function.Injective x
  · obtain ⟨a,ha,he⟩ := (gaussianBulkReference .two).exponentialSquare
    have ht := tendsto_jointPoisson_sine_density
      ((gaussianBulkReference .two).law : Measure AnchoredCountingState)
      (gaussianBulkReference .two).hierarchy ha he x hx
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro n
    apply integral_nonneg
    intro t
    apply Finset.prod_nonneg
    intro j _
    exact div_nonneg (poissonKernel_nonneg (by positivity) _) (nevanlinnaWeight_nonneg _)
  · rw [sineCorrelationDensity_eq_zero_of_not_injective x hx]

def weightedSineCorrelationDensity {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  (∏j,nevanlinnaWeight (x j)) * sineCorrelationDensity x

theorem continuous_weightedSineCorrelationDensity (q : ℕ) :
    Continuous (@weightedSineCorrelationDensity q) :=
  (continuous_finset_prod _ (fun j _ => continuous_nevanlinnaWeight.comp (continuous_apply j))).mul
    (continuous_sineCorrelationDensity q)

theorem weightedSineCorrelationDensity_nonneg {q : ℕ} (x : Fin q → ℝ) :
    0 ≤ weightedSineCorrelationDensity x :=
  mul_nonneg (Finset.prod_nonneg (fun _ _ => nevanlinnaWeight_nonneg _))
    (sineCorrelationDensity_nonneg x)

theorem integrable_nevanlinnaWeight_volume : Integrable nevanlinnaWeight :=
  integrable_inv_one_add_sq

theorem integral_nevanlinnaWeight_volume : ∫x,nevanlinnaWeight x = Real.pi :=
  integral_univ_inv_one_add_sq

theorem integrable_nevanlinnaWeight_product (q : ℕ) :
    Integrable (fun x : Fin q → ℝ => ∏j,nevanlinnaWeight (x j)) :=
  Integrable.fintype_prod (fun _ => integrable_nevanlinnaWeight_volume)

theorem integral_nevanlinnaWeight_product (q : ℕ) :
    (∫x : Fin q → ℝ, ∏j,nevanlinnaWeight (x j)) = Real.pi^q := by
  rw [integral_fintype_prod_eq_pow, integral_nevanlinnaWeight_volume, Fintype.card_fin]

theorem integrable_weightedSineCorrelationDensity (q : ℕ) :
    Integrable (@weightedSineCorrelationDensity q) := by
  refine ((integrable_nevanlinnaWeight_product q).mul_const
    ((q.factorial : ℝ) * (Real.pi⁻¹)^q)).mono'
    (continuous_weightedSineCorrelationDensity q).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (weightedSineCorrelationDensity_nonneg x)]
  exact mul_le_mul_of_nonneg_left (sineCorrelationDensity_le x)
    (Finset.prod_nonneg (fun _ _ => nevanlinnaWeight_nonneg _))

def weightedSineCorrelationMeasure (q : ℕ) : Measure (Fin q → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (weightedSineCorrelationDensity x))

instance weightedSineCorrelationMeasure_finite (q : ℕ) :
    IsFiniteMeasure (weightedSineCorrelationMeasure q) := by
  apply isFiniteMeasure_withDensity
  exact ((hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (weightedSineCorrelationDensity_nonneg))).mp
      (integrable_weightedSineCorrelationDensity q).hasFiniteIntegral).ne

end PolynomialWigner
