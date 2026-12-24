import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # The Poisson approximate identity

The normalized Cauchy density is a genuine approximate identity. Fubini and
bounded dominated convergence consequently recover finite measures from their
Poisson regularizations against compactly supported continuous tests.
-/
noncomputable section
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Filter Bornology
namespace PolynomialWigner

def cauchyDensity (x : ℝ) : ℝ := Real.pi⁻¹ * (1 + x ^ 2)⁻¹

def poissonKernel (c x : ℝ) : ℝ := c * cauchyDensity (c * x)

theorem cauchyDensity_nonneg (x : ℝ) : 0 ≤ cauchyDensity x := by
  dsimp [cauchyDensity]
  positivity

theorem integral_cauchyDensity : ∫ x, cauchyDensity x = 1 := by
  simp only [cauchyDensity, integral_const_mul, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel₀ Real.pi_ne_zero

theorem integrable_cauchyDensity : Integrable cauchyDensity :=
  integrable_inv_one_add_sq.const_mul _

theorem continuous_cauchyDensity : Continuous cauchyDensity := by
  apply continuous_const.mul
  exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => by positivity)

theorem cauchyDensity_decay :
    Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * cauchyDensity x)
      (cobounded ℝ) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => Real.pi⁻¹ * ‖x‖⁻¹) (cobounded ℝ) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul Real.pi⁻¹
  apply squeeze_zero' (Filter.Eventually.of_forall (fun x : ℝ => mul_nonneg (by positivity) (cauchyDensity_nonneg x))) ?_ hlim
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℝ)).eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Module.finrank_self, pow_one, cauchyDensity]
  rw [mul_left_comm, mul_le_mul_iff_of_pos_left (inv_pos.mpr Real.pi_pos)]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hx]
  simpa only [Real.norm_eq_abs, ← sq, sq_abs, one_mul] using (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) : x^2 ≤ 1+x^2)

theorem poissonKernel_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ poissonKernel c x :=
  mul_nonneg hc (cauchyDensity_nonneg _)

theorem poissonKernel_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : poissonKernel c x ≤ c * Real.pi⁻¹ := by
  dsimp [poissonKernel, cauchyDensity]
  calc
    c * (Real.pi⁻¹ * (1 + (c*x)^2)⁻¹) ≤ c * (Real.pi⁻¹ * 1) := by
      gcongr
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (c*x)])
    _ = _ := by ring

theorem continuous_poissonKernel (c : ℝ) : Continuous (poissonKernel c) :=
  continuous_const.mul (continuous_cauchyDensity.comp (continuous_const.mul continuous_id))

theorem integrable_poissonKernel {c : ℝ} (hc : c ≠ 0) : Integrable (poissonKernel c) :=
  (integrable_cauchyDensity.comp_mul_left' hc).const_mul c

theorem integral_poissonKernel {c : ℝ} (hc : 0 < c) : ∫ x, poissonKernel c x = 1 := by
  simp only [poissonKernel, integral_const_mul, Measure.integral_comp_mul_left, integral_cauchyDensity]
  simp only [smul_eq_mul, mul_one, abs_of_pos (inv_pos.mpr hc)]
  exact mul_inv_cancel₀ hc.ne'

theorem integral_poissonKernel_sub {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ∫ x, poissonKernel c (t - x) = 1 := by
  simpa only [sub_eq_add_neg] using
    (integral_neg_eq_self (fun x => poissonKernel c (t + x)) volume).trans
      ((integral_add_left_eq_self (fun x => poissonKernel c x) t).trans (integral_poissonKernel hc))

/-- Convolution with the Poisson density recovers every compact continuous test. -/
theorem tendsto_poissonKernel_integral (f : ℝ →C_c ℝ) (t : ℝ) :
    Tendsto (fun c : ℝ => ∫ x, poissonKernel c (t - x) * f x) atTop (𝓝 (f t)) := by
  simpa only [Module.finrank_self, pow_one, smul_eq_mul, poissonKernel] using
    tendsto_integral_comp_smul_smul_of_integrable' cauchyDensity_nonneg integral_cauchyDensity
      cauchyDensity_decay (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) f.continuous.continuousAt (x₀ := t)

theorem integrable_poissonKernel_mul (f : ℝ →C_c ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    Integrable (fun x => poissonKernel c (t-x) * f x) := by
  apply (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).bdd_mul
  · exact ((continuous_poissonKernel c).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ⟨c * Real.pi⁻¹, fun x => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hc.le _)]
    exact poissonKernel_le hc.le _

theorem norm_integral_poissonKernel_mul_le (f : ℝ →C_c ℝ) {c C : ℝ}
    (hc : 0 < c) (hC : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    ‖∫ x, poissonKernel c (t-x) * f x‖ ≤ C := by
  have hk : Integrable (fun x => poissonKernel c (t-x)) := by
    simpa only [sub_eq_add_neg] using ((integrable_poissonKernel hc.ne').comp_add_left t).comp_neg
  calc
    _ ≤ ∫ x, ‖poissonKernel c (t-x) * f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, poissonKernel c (t-x) * C := by
      apply integral_mono (integrable_poissonKernel_mul f hc t).norm (hk.mul_const C)
      intro x
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hc.le _)]
      exact mul_le_mul_of_nonneg_left (hC x) (poissonKernel_nonneg hc.le _)
    _ = C := by rw [integral_mul_const, integral_poissonKernel_sub hc, one_mul]

theorem integrable_poissonKernel_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : ℝ × ℝ => poissonKernel c (p.2-p.1) * f p.1) (volume.prod μ) := by
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ := μ) (c * Real.pi⁻¹))
  apply hi.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (((continuous_poissonKernel c).comp (continuous_snd.sub continuous_fst)).mul
      (f.continuous.comp continuous_fst)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hc.le _), mul_comm]
    exact mul_le_mul_of_nonneg_left (poissonKernel_le hc.le _) (norm_nonneg _)

/-- Fubini writes a Poisson-smoothed measure pairing as the integral of a
Poisson-smoothed compact test against the original finite measure. -/
theorem poissonKernel_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ x, f x * (∫ t, poissonKernel c (t-x) ∂μ)) =
      ∫ t, (∫ x, poissonKernel c (t-x) * f x) ∂μ := by
  simpa only [integral_mul_const, mul_comm] using
    integral_integral_swap (μ := (volume : Measure ℝ)) (ν := μ) (f := fun x t : ℝ => poissonKernel c (t-x) * f x) (integrable_poissonKernel_pairing μ f hc)

/-- Actual finite measures are recovered by their Poisson regularizations. -/
theorem tendsto_poissonKernel_measure_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x * (∫ t, poissonKernel ((n:ℝ)+1) (t-x) ∂μ))
      atTop (𝓝 (∫ t, f t ∂μ)) := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n t => ∫ x, poissonKernel ((n:ℝ)+1) (t-x) * f x)
    (f := f) (fun _ => C) (fun n => ?_) (integrable_const C)
    (fun n => Filter.Eventually.of_forall fun t => norm_integral_poissonKernel_mul_le f (by positivity) hC t)
    (Filter.Eventually.of_forall fun t => (tendsto_poissonKernel_integral f t).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  · exact hlim.congr (fun n => (poissonKernel_pairing μ f (show 0 < (n:ℝ)+1 by positivity)).symm)
  · exact (integrable_poissonKernel_pairing μ f (show 0 < (n:ℝ)+1 by positivity)).integral_prod_right.aestronglyMeasurable

end PolynomialWigner
