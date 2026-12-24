import PolynomialWigner.Stochastic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Expectation bounds from stochastic domination and polynomial moments

This supplies the unbounded-error version of the passage to expectation after
(4.51). A polynomial second-moment bound is sufficient: Cauchy--Schwarz makes
the contribution of the exceptional event negligible. No pointwise polynomial
bound on the random variable is assumed.
-/

noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter

namespace PolynomialWigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cauchy--Schwarz on an event, bounded by the unrestricted second moment. -/
theorem setIntegral_abs_le_sqrt_second_moment [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h₂ : Integrable (fun ω => f ω ^ 2) μ)
    (s : Set Ω) :
    (∫ ω in s, |f ω| ∂μ) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
  have hfLp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h₂
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict s)
    Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) (μ.restrict s) by simpa using hfLp.restrict s)
    (show MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 2) (μ.restrict s) from memLp_const 1)
  have hcs' : (∫ ω in s, |f ω| ∂μ) ≤
      Real.sqrt (∫ ω in s, f ω ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
    simpa only [Real.norm_eq_abs, abs_one, mul_one, Real.one_rpow, one_pow, Real.rpow_two,
      sq_abs, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
      ← Real.sqrt_eq_rpow] using hcs
  apply hcs'.trans
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (integral_mono_measure μ.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) h₂)) (Real.sqrt_nonneg _)

/-- Split the expectation at a threshold. The exceptional contribution is
controlled by its probability and a second moment, allowing unbounded errors. -/
theorem integral_abs_le_threshold_add_sqrt_tail [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (h₂ : Integrable (fun ω => f ω ^ 2) μ)
    {t M δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hbound : (∫ ω, f ω ^ 2 ∂μ) ≤ M)
    (htail : μ {ω | t < |f ω|} ≤ ENNReal.ofReal δ) :
    (∫ ω, |f ω| ∂μ) ≤ t + Real.sqrt M * Real.sqrt δ := by
  let s := {ω | t < |f ω|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hfi : Integrable f μ :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr h₂)
  have htailR : μ.real s ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  have hsbound : (∫ ω in s, |f ω| ∂μ) ≤ Real.sqrt M * Real.sqrt δ := by
    apply (setIntegral_abs_le_sqrt_second_moment hf h₂ s).trans
    exact mul_le_mul (Real.sqrt_le_sqrt hbound) (Real.sqrt_le_sqrt htailR)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc : (∫ ω in sᶜ, |f ω| ∂μ) ≤ t * μ.real sᶜ := by
    have hn := norm_setIntegral_le_of_norm_le_const (f := fun ω => |f ω|) (C := t)
      (measure_lt_top μ sᶜ) (fun ω (hω : ω ∈ sᶜ) => by
        simp only [Real.norm_eq_abs, abs_abs]
        exact not_lt.mp hω)
    exact (le_abs_self _).trans hn
  calc
    (∫ ω, |f ω| ∂μ) = (∫ ω in s, |f ω| ∂μ) + (∫ ω in sᶜ, |f ω| ∂μ) :=
      (integral_add_compl hs hfi.abs).symm
    _ ≤ Real.sqrt M * Real.sqrt δ + t * μ.real sᶜ := add_le_add hsbound hc
    _ ≤ Real.sqrt M * Real.sqrt δ + t * 1 :=
      add_le_add_left (mul_le_mul_of_nonneg_left measureReal_le_one ht) _
    _ = t + Real.sqrt M * Real.sqrt δ := by ring

/-- Stochastic domination at scale `N⁻ᶜ` and any fixed polynomial second
moment give the expected absolute-value bound `O(N⁻ᶜ⁺ᵋ)`. -/
theorem StochasticallyDominated.integral_abs_le_of_second_moment
    [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ} {c b C : ℝ}
    (hA : StochasticallyDominated μ A (fun N => (N : ℝ) ^ (-c)))
    (hC : 0 ≤ C)
    (hm : ∀ᶠ N in atTop, Measurable (A N) ∧
      Integrable (fun ω => A N ω ^ 2) μ ∧
      (∫ ω, A N ω ^ 2 ∂μ) ≤ C * (N : ℝ) ^ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (∫ ω, |A N ω| ∂μ) ≤
      (1 + Real.sqrt C) * (N : ℝ) ^ (-c + ε) := by
  let D : ℝ := max (b + 2 * c) 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [hm, hA.2 ε D hε hD, eventually_ge_atTop 1] with N hmN htail hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hprod : (N : ℝ) ^ b * (N : ℝ) ^ (-D) ≤ ((N : ℝ) ^ (-c)) ^ 2 := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_mul_natCast hNpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    dsimp [D]
    norm_num
    linarith [le_max_left (b + 2 * c) 0]
  have hroot : Real.sqrt (C * (N : ℝ) ^ b) * Real.sqrt ((N : ℝ) ^ (-D)) ≤
      Real.sqrt C * (N : ℝ) ^ (-c) := by
    calc
      _ = Real.sqrt (C * ((N : ℝ) ^ b * (N : ℝ) ^ (-D))) := by
        rw [← Real.sqrt_mul (mul_nonneg hC (Real.rpow_nonneg hNpos.le b))]
        congr 1
        ring
      _ ≤ Real.sqrt (C * ((N : ℝ) ^ (-c)) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod hC)
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (Real.rpow_nonneg hNpos.le (-c))]
  have hthreshold : (N : ℝ) ^ ε * (N : ℝ) ^ (-c) = (N : ℝ) ^ (-c + ε) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hscale : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-c + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsplit := integral_abs_le_threshold_add_sqrt_tail hmN.1 hmN.2.1
    (mul_nonneg (Real.rpow_nonneg hNpos.le ε) (Real.rpow_nonneg hNpos.le (-c)))
    (Real.rpow_nonneg hNpos.le (-D)) hmN.2.2 htail
  rw [hthreshold] at hsplit
  calc
    _ ≤ (N : ℝ) ^ (-c + ε) +
        Real.sqrt (C * (N : ℝ) ^ b) * Real.sqrt ((N : ℝ) ^ (-D)) := hsplit
    _ ≤ (N : ℝ) ^ (-c + ε) + Real.sqrt C * (N : ℝ) ^ (-c) := add_le_add_left hroot _
    _ ≤ (N : ℝ) ^ (-c + ε) + Real.sqrt C * (N : ℝ) ^ (-c + ε) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)) _
    _ = _ := by ring

/-- A complex random variable with integrable squared norm is integrable on
a finite measure space. Thus the expectation estimates below never use the
totalized value of a nonintegrable Bochner integral. -/
theorem integrable_complex_of_integrable_norm_sq [IsFiniteMeasure μ]
    {F : Ω → ℂ} (hF : Measurable F) (h₂ : Integrable (fun ω => ‖F ω‖ ^ 2) μ) :
    Integrable F μ :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr h₂)

/-- Complex expectations satisfy the same rate under a polynomial second
moment bound. Integrability is also included in the conclusion. -/
theorem StochasticallyDominated.norm_integral_le_of_second_moment
    [IsProbabilityMeasure μ] {F : ℕ → Ω → ℂ} {c b C : ℝ}
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖) (fun N => (N : ℝ) ^ (-c)))
    (hC : 0 ≤ C)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧
      Integrable (fun ω => ‖F N ω‖ ^ 2) μ ∧
      (∫ ω, ‖F N ω‖ ^ 2 ∂μ) ≤ C * (N : ℝ) ^ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, Integrable (F N) μ ∧
      ‖∫ ω, F N ω ∂μ‖ ≤ (1 + Real.sqrt C) * (N : ℝ) ^ (-c + ε) := by
  have hm' : ∀ᶠ N in atTop, Measurable (fun ω => ‖F N ω‖) ∧
      Integrable (fun ω => ‖F N ω‖ ^ 2) μ ∧
      (∫ ω, ‖F N ω‖ ^ 2 ∂μ) ≤ C * (N : ℝ) ^ b := by
    filter_upwards [hm] with N hN
    exact ⟨continuous_norm.measurable.comp hN.1, hN.2⟩
  have hrate := (_root_.PolynomialWigner.StochasticallyDominated.integral_abs_le_of_second_moment hF) hC hm' hε
  filter_upwards [hm, hrate] with N hmN hN
  refine ⟨integrable_complex_of_integrable_norm_sq hmN.1 hmN.2.1, ?_⟩
  exact (norm_integral_le_integral_norm _).trans (by
    simpa only [abs_of_nonneg (norm_nonneg _)] using hN)

/-- Every exponent strictly smaller than the stochastic decay exponent is
an expectation decay exponent, as required in Proposition 4.8. -/
theorem StochasticallyDominated.norm_integral_rate_of_second_moment
    [IsProbabilityMeasure μ] {F : ℕ → Ω → ℂ} {c b C c' : ℝ}
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖) (fun N => (N : ℝ) ^ (-c)))
    (hC : 0 ≤ C)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧
      Integrable (fun ω => ‖F N ω‖ ^ 2) μ ∧
      (∫ ω, ‖F N ω‖ ^ 2 ∂μ) ≤ C * (N : ℝ) ^ b)
    (hc' : c' < c) :
    ∀ᶠ N in atTop, Integrable (F N) μ ∧
      ‖∫ ω, F N ω ∂μ‖ ≤ (1 + Real.sqrt C) * (N : ℝ) ^ (-c') := by
  have hε : 0 < c - c' := sub_pos.mpr hc'
  have h := (_root_.PolynomialWigner.StochasticallyDominated.norm_integral_le_of_second_moment hF) hC hm hε
  simpa only [show -c + (c - c') = -c' by ring] using h

/-- In particular, polynomial second moments suffice for the complex
expectation to vanish; a deterministic pointwise bound is unnecessary. -/
theorem StochasticallyDominated.expectation_tendsto_zero_of_second_moment
    [IsProbabilityMeasure μ] {F : ℕ → Ω → ℂ} {c b C : ℝ}
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖) (fun N => (N : ℝ) ^ (-c)))
    (hc : 0 < c) (hC : 0 ≤ C)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧
      Integrable (fun ω => ‖F N ω‖ ^ 2) μ ∧
      (∫ ω, ‖F N ω‖ ^ 2 ∂μ) ≤ C * (N : ℝ) ^ b) :
    Tendsto (fun N => ∫ ω, F N ω ∂μ) atTop (𝓝 0) := by
  have hc2 : 0 < c / 2 := by linarith
  have h := _root_.PolynomialWigner.StochasticallyDominated.norm_integral_rate_of_second_moment (c' := c / 2) hF hC hm (by linarith)
  have hb : ∀ᶠ N in atTop,
      ‖∫ ω, F N ω ∂μ‖ ≤ (1 + Real.sqrt C) * (N : ℝ) ^ (-(c / 2)) := by
    filter_upwards [h] with N hN
    exact hN.2
  apply squeeze_zero_norm' hb
  simpa using ((tendsto_rpow_neg_atTop hc2).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul
      (1 + Real.sqrt C)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.expectation_tendsto_zero_of_second_moment
  StochasticallyDominated.integral_abs_le_of_second_moment
  StochasticallyDominated.norm_integral_le_of_second_moment
  StochasticallyDominated.norm_integral_rate_of_second_moment)
end BourgadeHuang
