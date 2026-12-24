import PolynomialWigner.LoopEquations
import Mathlib.Analysis.MeanInequalities

/-! Finite-product Hölder bounds for dependent complex observables. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000

theorem prod_le_average_pow_card {q : ℕ} (hq : 0<q) (f : Fin q → ℝ) (hf : ∀j, 0≤f j) :
    (∏j,f j)≤(q:ℝ)⁻¹*∑j,(f j)^q := by
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin q => (q:ℝ)⁻¹) (fun j => (f j)^q)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
    (by simp [hq0]) (fun j _ => pow_nonneg (hf j) _)
  simpa only [Real.pow_rpow_inv_natCast (hf _) hq.ne',Finset.mul_sum] using h

theorem integrable_finite_complex_product {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (hq : 0<q) (μ : Measure Ω) (F : Fin q → Ω → ℂ)
    (hm : ∀j,AEStronglyMeasurable (F j) μ)
    (hi : ∀j,Integrable (fun x => ‖F j x‖^q) μ) :
    Integrable (fun x => ∏j,F j x) μ := by
  apply (integrable_finset_sum Finset.univ (fun j _ => hi j)).mono'
    (Finset.aestronglyMeasurable_prod _ (fun j _ => hm j))
  filter_upwards [] with x
  rw [norm_prod]
  exact prod_le_sum_pow_card hq (fun j => ‖F j x‖) (fun _ => norm_nonneg _)

theorem integral_norm_finite_complex_product_le {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (hq : 0<q) (μ : Measure Ω) (F : Fin q → Ω → ℂ)
    (hm : ∀j,AEStronglyMeasurable (F j) μ)
    (hi : ∀j,Integrable (fun x => ‖F j x‖^q) μ)
    (B : Fin q → ℝ) (hB : ∀j,0<B j)
    (hb : ∀j,(∫ x, ‖F j x‖^q ∂μ)≤(B j)^q) :
    (∫ x, ‖∏j,F j x‖ ∂μ)≤∏j,B j := by
  let g : Fin q → Ω → ℝ := fun j x => ‖F j x‖/B j
  have hg0 (j : Fin q) (x : Ω) : 0≤g j x := div_nonneg (norm_nonneg _) (hB j).le
  have hgm (j : Fin q) : AEStronglyMeasurable (g j) μ := by
    simpa only [g,div_eq_mul_inv] using (hm j).norm.mul_const (B j)⁻¹
  have hgi (j : Fin q) : Integrable (fun x => (g j x)^q) μ := by
    simpa only [g,div_pow] using (hi j).div_const ((B j)^q)
  have hgb (j : Fin q) : (∫ x,(g j x)^q ∂μ)≤1 := by
    simp only [g,div_pow,integral_div]
    exact (div_le_one (pow_pos (hB j) q)).mpr (hb j)
  have hgs : Integrable (fun x => ∑j,(g j x)^q) μ :=
    integrable_finset_sum _ (fun j _ => hgi j)
  have hgp : Integrable (fun x => ∏j,g j x) μ := by
    apply hgs.mono' (Finset.aestronglyMeasurable_prod _ (fun j _ => hgm j))
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun j _ => hg0 j x))]
    exact prod_le_sum_pow_card hq (fun j => g j x) (fun j => hg0 j x)
  have hgpone : (∫ x,∏j,g j x ∂μ)≤1 := by
    calc
      _ ≤ ∫ x,(q:ℝ)⁻¹*∑j,(g j x)^q ∂μ :=
        integral_mono hgp (hgs.const_mul _) (fun x =>
          prod_le_average_pow_card hq (fun j => g j x) (fun j => hg0 j x))
      _ = (q:ℝ)⁻¹*∑j,∫ x,(g j x)^q ∂μ := by
        rw [integral_const_mul,integral_finset_sum _ (fun j _ => hgi j)]
      _ ≤ (q:ℝ)⁻¹*∑_j : Fin q,(1:ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hgb j))
          (inv_nonneg.mpr (Nat.cast_nonneg q))
      _ = 1 := by simp [show (q:ℝ)≠0 by exact_mod_cast hq.ne']
  have he (x : Ω) : ‖∏j,F j x‖=(∏j,B j)*(∏j,g j x) := by
    rw [norm_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp [g]
    field_simp [(hB j).ne']
  simp_rw [he]
  rw [integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hgpone
    (Finset.prod_nonneg (fun j _ => (hB j).le))

theorem norm_integral_finite_complex_product_le {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (hq : 0<q) (μ : Measure Ω) (F : Fin q → Ω → ℂ)
    (hm : ∀j,AEStronglyMeasurable (F j) μ)
    (hi : ∀j,Integrable (fun x => ‖F j x‖^q) μ)
    (B : Fin q → ℝ) (hB : ∀j,0<B j)
    (hb : ∀j,(∫ x, ‖F j x‖^q ∂μ)≤(B j)^q) :
    ‖∫ x,∏j,F j x ∂μ‖≤∏j,B j :=
  (norm_integral_le_integral_norm _).trans
    (integral_norm_finite_complex_product_le hq μ F hm hi B hB hb)

end PolynomialWigner
