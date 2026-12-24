import PolynomialWigner.LoopEquations
import PolynomialWigner.FactorialTopology

/-!
# Exponential moments of limiting compact statistics

The sharper factorial bounds pass through vague convergence using continuous
compact statistics. Thus every bounded interval count of a subsequential target
has an exponential-square moment. No finite-size exponential bound uniform in
all moment orders is used.
-/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

/-- Every compact linear statistic of a vague limit inherits factorial even-moment
bounds from the loop hierarchy. -/
theorem target_linearStatistic_factorial_moments_of_hierarchy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : ApproximateHierarchy μ β x center)
    (ξ : ℕ → Ω → LocalCountingMeasure) (hξ : ∀ N, Measurable (ξ N))
    (hmeasure : ∀ N ω, (ξ N ω).measure = ∑ i, Measure.dirac (x N ω i))
    (target : TargetProcess) (hw : VagueLawConverges μ ξ target.law)
    (f : ℝ →C_c ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ,
      Integrable (fun c : LocalCountingMeasure => (∫ y, f y ∂c.measure) ^ (2 * q)) target.law ∧
      (∫ c, (∫ y, f y ∂c.measure) ^ (2 * q) ∂target.law) ≤ C ^ q * (q.factorial : ℝ) := by
  letI := target.probability
  obtain ⟨R, B, hR, hB, hb, hs⟩ := linear_test_box_bound f
  let F : LocalCountingMeasure → ℝ := fun c => ∫ y, f y ∂c.measure
  have hF : Continuous F := continuous_linearStatistic f
  let D : ℝ := B * (1 + R ^ 2)
  have hD : 0 ≤ D := mul_nonneg hB (by positivity)
  have hbcount (c) : |F c| ≤ B * (c.measure (Set.Icc (-R) R)).toReal :=
    abs_linearStatistic_le_count f (-R) R B hb hs c
  have hbsource (N ω) : |F (ξ N ω)| ≤ D * ‖microscopicResolvent (x N ω) center Complex.I‖ := by
    apply (hbcount _).trans
    rw [hmeasure, finite_dirac_count]
    have hh := mul_le_mul_of_nonneg_left
      (particleCount_le_resolvent (x N ω) center (-R) R R hR.le le_rfl le_rfl) hB
    simpa only [D, mul_assoc] using hh
  have hsource (p : ℕ) (N : ℕ) : Integrable (fun ω => F (ξ N ω) ^ p) μ := by
    apply ((integrable_microscopicResolvent_norm_pow (μ := μ) (hx N) center
      (w := Complex.I) (by simp) p).const_mul (D ^ p)).mono'
      ((hF.measurable.comp (hξ N)).pow_const p).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun ω => ?_
    simpa only [Real.norm_eq_abs, abs_pow, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hbsource N ω) p
  have htarget (p : ℕ) : Integrable (fun c => F c ^ p) target.law := by
    apply ((target.count_moments_integrable (-R) R p).const_mul (B ^ p)).mono'
      (hF.measurable.pow_const p).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun c => ?_
    simpa only [Real.norm_eq_abs, abs_pow, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hbcount c) p
  have hmoment_le (p : ℕ) (N : ℕ) :
      (∫ ω, F (ξ N ω) ^ (2 * p) ∂μ) ≤ D ^ (2 * p) *
        (∫ ω, ‖microscopicResolvent (x N ω) center Complex.I‖ ^ (2 * p) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono (hsource _ N)
      ((integrable_microscopicResolvent_norm_pow (μ := μ) (hx N) center (by simp) _).const_mul _)
    intro ω
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hbsource N ω) (2 * p)
    simpa only [mul_pow, pow_mul, sq_abs] using hh
  have hlim (q : ℕ) : Tendsto (fun N => ∫ ω, F (ξ N ω) ^ (2 * q) ∂μ)
      atTop (𝓝 (∫ c, F c ^ (2 * q) ∂target.law)) := by
    obtain ⟨M, hM⟩ := uniform_resolvent_moments_I_of_hierarchy μ β x center hx h (2 * (2 * q))
    have hsquare (a : ℝ) : (a ^ (2 * q)) ^ 2 = a ^ (2 * (2 * q)) := by ring
    apply vagueLawConverges_integral_of_second_moments μ ξ hξ target.law hw
      (fun c => F c ^ (2 * q)) (hF.pow _) (hsource _) _
      (D ^ (2 * (2 * q)) * M) _ (htarget _) _
    · intro N
      simpa only [hsquare] using hsource (2 * (2 * q)) N
    · intro N
      simp only [hsquare]
      exact (hmoment_le (2 * q) N).trans
        (mul_le_mul_of_nonneg_left (hM N) (pow_nonneg hD _))
    · simpa only [hsquare] using htarget (2 * (2 * q))
  obtain ⟨C₀, hC₀, hevent⟩ := eventually_factorial_resolvent_moments_of_hierarchy
    μ β x center hx h (w := Complex.I) (by simp)
  let C := max 1 (D ^ 2 * C₀)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun q => ⟨htarget _, ?_⟩⟩
  apply le_of_tendsto (hlim q)
  filter_upwards [hevent q] with N hN
  calc
    (∫ ω, F (ξ N ω) ^ (2 * q) ∂μ) ≤ D ^ (2 * q) * (C₀ ^ q * (q.factorial : ℝ)) :=
      (hmoment_le q N).trans (mul_le_mul_of_nonneg_left hN (pow_nonneg hD _))
    _ = (D ^ 2 * C₀) ^ q * (q.factorial : ℝ) := by simp only [D, mul_pow, pow_mul]; ring
    _ ≤ C ^ q * (q.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (zero_le_one.trans hC₀)) (le_max_right _ _) q)
        (by positivity)

/-- A compact linear statistic of any such limit has an exponential-square moment. -/
theorem target_linearStatistic_exp_sq_of_hierarchy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : ApproximateHierarchy μ β x center)
    (ξ : ℕ → Ω → LocalCountingMeasure) (hξ : ∀ N, Measurable (ξ N))
    (hmeasure : ∀ N ω, (ξ N ω).measure = ∑ i, Measure.dirac (x N ω i))
    (target : TargetProcess) (hw : VagueLawConverges μ ξ target.law)
    (f : ℝ →C_c ℝ) :
    ∃ t : ℝ, 0 < t ∧
      Integrable (fun c : LocalCountingMeasure => Real.exp (t * (∫ y, f y ∂c.measure) ^ 2)) target.law := by
  obtain ⟨C, hC, hb⟩ := target_linearStatistic_factorial_moments_of_hierarchy
    μ β x center hx h ξ hξ hmeasure target hw f
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨(2 * C)⁻¹, by positivity, ?_⟩
  apply integrable_exp_sq_of_factorial_moments target.law
    (fun c => ∫ y, f y ∂c.measure) (continuous_linearStatistic f).measurable.aestronglyMeasurable
    hCpos.le (by positivity) _ (fun q => (hb q).1) (fun q => (hb q).2)
  have he : (2 * C)⁻¹ * C = (1 / 2 : ℝ) := by field_simp; ring
  rw [he]
  norm_num

/-- An interval count is bounded by its continuous compact cutoff statistic. -/
theorem count_le_cutoff_linearStatistic (c : LocalCountingMeasure) (R : ℝ) :
    (c.measure (Set.Icc (-R) R)).toReal ≤
      ∫ y, compactIntervalCutoff R y ∂c.measure := by
  have hi : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ))) c.measure := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top)
  have hh := integral_mono hi
    ((compactIntervalCutoff R).continuous.integrable_of_hasCompactSupport
      (compactIntervalCutoff R).hasCompactSupport) (fun y => ?_)
  · change c.measure.real (Set.Icc (-R) R) ≤ _
    rw [← integral_indicator_one measurableSet_Icc]
    exact hh
  · by_cases hy : y ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hy, compactIntervalCutoff, CompactlySupportedContinuousMap.coe_mk]
      exact (intervalCutoff_eq_one hy).ge
    · simp only [Set.indicator_of_not_mem hy]
      exact (intervalCutoff_mem_Icc R y).1

/-- Every bounded interval count of the vague target has an exponential-square
moment, deduced from the loop hierarchy and the proved factorial growth. -/
theorem target_count_exp_sq_of_hierarchy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : ApproximateHierarchy μ β x center)
    (ξ : ℕ → Ω → LocalCountingMeasure) (hξ : ∀ N, Measurable (ξ N))
    (hmeasure : ∀ N ω, (ξ N ω).measure = ∑ i, Measure.dirac (x N ω i))
    (target : TargetProcess) (hw : VagueLawConverges μ ξ target.law) (a b : ℝ) :
    ∃ t : ℝ, 0 < t ∧ Integrable
      (fun c : LocalCountingMeasure => Real.exp (t * (c.measure (Set.Icc a b)).toReal ^ 2)) target.law := by
  let R := |a| + |b|
  have hsub : Set.Icc a b ⊆ Set.Icc (-R) R := by
    intro y hy
    dsimp [R]
    constructor <;> linarith [hy.1, hy.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  obtain ⟨t, ht, hi⟩ := target_linearStatistic_exp_sq_of_hierarchy
    μ β x center hx h ξ hξ hmeasure target hw (compactIntervalCutoff R)
  refine ⟨t, ht, ?_⟩
  have hm : AEStronglyMeasurable
      (fun c : LocalCountingMeasure => (c.measure (Set.Icc a b)).toReal) target.law := by
    simpa only [pow_one] using (target.count_moments_integrable a b 1).aestronglyMeasurable
  apply hi.mono'
    (Real.continuous_exp.comp_aestronglyMeasurable ((hm.pow 2).const_mul t))
  refine Filter.Eventually.of_forall fun c => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
  exact (ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono hsub)).trans
    (count_le_cutoff_linearStatistic c R)


end PolynomialWigner
