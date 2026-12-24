import PolynomialWigner.JointCountingSubsequence
import PolynomialWigner.LoopEquations

/-!
# Actual laws of valid anchored counting states

Closedness of the Nevanlinna cutoff constraints passes their validity to the
joint weak limit. Pullback to that closed subtype then gives a law of genuine
anchored counting states. Every anchor norm moment, its factorial growth, and an
exponential-square moment are derived from the finite loop hierarchy.
-/
noncomputable section
open scoped BigOperators Topology ENNReal BoundedContinuousFunction
open MeasureTheory Filter Set
namespace PolynomialWigner

/-- The actual scaled spectrum and its resolvent value at `i`, bundled as a valid state. -/
def scaledAnchoredState {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ) (N : ℕ) (ω : Ω) : AnchoredCountingState :=
  ⟨(process.configuration N ω,
      microscopicResolvent (scaledParticles spectrum E σ N ω) center Complex.I),
    validAnchoredCountingState_finite _ center _ (process.measure_eq N ω)⟩

theorem measurable_scaledAnchoredState {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ) (N : ℕ) :
    Measurable (scaledAnchoredState spectrum E σ center process N) :=
  ((process.measurable_configuration N).prodMk
    (measurable_microscopicResolvent (measurable_scaledParticles spectrum E σ N) center
      (by simp))).subtype_mk

/-- A joint weak limit of the actual finite states is almost surely a valid
Nevanlinna counting state; this is a closed-support theorem, not an assumption. -/
theorem ae_validAnchoredCountingState_of_joint_limit
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ) (r : ℕ → ℕ)
    (ν : ProbabilityMeasure JointCountingState)
    (hw : WeakLawConverges μ (fun N ω =>
      (scaledAnchoredState spectrum E σ center process (r N) ω).val) (ν : Measure JointCountingState)) :
    ∀ᵐ s ∂(ν : Measure JointCountingState), ValidAnchoredCountingState s := by
  letI : MetricSpace JointCountingState := TopologicalSpace.metrizableSpaceMetric JointCountingState
  exact hw.ae_mem_closed
    (fun N => (measurable_scaledAnchoredState spectrum E σ center process (r N)).subtype_val)
    ν isClosed_validAnchoredCountingState (fun N ω =>
      (scaledAnchoredState spectrum E σ center process (r N) ω).property)

/-- The full loop hierarchy produces a weakly convergent subsequence with a law on
the actual closed space of valid anchored counting measures. -/
theorem exists_anchoredLaw_subsequence_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center) :
    ∃ (ν : ProbabilityMeasure AnchoredCountingState) (r : ℕ → ℕ), StrictMono r ∧
      WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
        (ν : Measure AnchoredCountingState) := by
  letI : MetricSpace JointCountingState := TopologicalSpace.metrizableSpaceMetric JointCountingState
  obtain ⟨ν, r, hr, hw⟩ := exists_joint_subsequence_of_hierarchy spectrum E σ center process h
  have hw' : WeakLawConverges μ (fun N ω =>
      (scaledAnchoredState spectrum E σ center process (r N) ω).val)
      (ν : Measure JointCountingState) := hw
  have hs := ae_validAnchoredCountingState_of_joint_limit spectrum E σ center process r ν hw'
  have hf : MeasurableEmbedding (Subtype.val : AnchoredCountingState → JointCountingState) :=
    MeasurableEmbedding.subtype_coe isClosed_validAnchoredCountingState.measurableSet
  have hν : (ν : Measure JointCountingState) (Set.range (Subtype.val : AnchoredCountingState → JointCountingState))ᶜ = 0 := by
    have hrange : Set.range (Subtype.val : AnchoredCountingState → JointCountingState) =
        {p | ValidAnchoredCountingState p} := by
      ext p
      simp
    rw [hrange]
    exact ae_iff.mp hs
  refine ⟨embeddingPullbackLaw hf ν hν, r, hr, ?_⟩
  exact WeakLawConverges.lift_embedding
    (fun N => measurable_scaledAnchoredState spectrum E σ center process (r N))
    Topology.IsEmbedding.subtypeVal hf ν hν hw'

/-- Every anchor norm moment is integrable and converges to its genuine limiting
integral. The higher source moment needed for uniform integrability comes from
the same loop hierarchy. -/
theorem anchored_anchor_moments_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) (q : ℕ) :
    Integrable (fun s : AnchoredCountingState => ‖s.val.2‖ ^ q) (ν : Measure AnchoredCountingState) ∧
      Tendsto (fun N => ∫ ω, ‖microscopicResolvent (scaledParticles spectrum E σ (r N) ω)
        center Complex.I‖ ^ q ∂μ) atTop (𝓝 (∫ s, ‖s.val.2‖ ^ q ∂(ν : Measure AnchoredCountingState))) := by
  have hx := measurable_scaledParticles spectrum E σ
  obtain ⟨M, hM⟩ := uniform_resolvent_moments_I_of_hierarchy μ β
    (scaledParticles spectrum E σ) center hx h (2 * q)
  exact hw.integral_norm_pow
    (fun N => measurable_scaledAnchoredState spectrum E σ center process (r N))
    (fun s => s.val.2) (continuous_snd.comp continuous_subtype_val) q
    (fun N => integrable_microscopicResolvent_norm_pow (hx (r N)) center (w := Complex.I) (by simp) (2 * q))
    M (fun N => hM (r N))

/-- One common factorial scale controls every even anchor moment of the actual limit. -/
theorem anchored_anchor_factorial_moments_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (hr : StrictMono r) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ,
      Integrable (fun s : AnchoredCountingState => ‖s.val.2‖ ^ (2 * q)) (ν : Measure AnchoredCountingState) ∧
      (∫ s, ‖s.val.2‖ ^ (2 * q) ∂(ν : Measure AnchoredCountingState)) ≤ C ^ q * (q.factorial : ℝ) := by
  obtain ⟨C, hC, hb⟩ := eventually_factorial_resolvent_moments_of_hierarchy μ β
    (scaledParticles spectrum E σ) center (measurable_scaledParticles spectrum E σ) h
    (w := Complex.I) (by simp)
  refine ⟨C, hC, fun q => ?_⟩
  obtain ⟨hi, hlim⟩ := anchored_anchor_moments_of_hierarchy spectrum E σ center process h r ν hw (2 * q)
  exact ⟨hi, le_of_tendsto hlim (hr.tendsto_atTop.eventually (hb q))⟩

/-- The anchor of the constructed limiting state has a genuine exponential-square
moment, with positive radius derived from the loop hierarchy. -/
theorem anchored_anchor_exp_sq_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (hr : StrictMono r) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun s : AnchoredCountingState => Real.exp (t * ‖s.val.2‖ ^ 2))
      (ν : Measure AnchoredCountingState) := by
  obtain ⟨C, hC, hb⟩ := anchored_anchor_factorial_moments_of_hierarchy spectrum E σ center process h r hr ν hw
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨(2 * C)⁻¹, by positivity, ?_⟩
  apply integrable_exp_sq_of_factorial_moments (ν : Measure AnchoredCountingState)
    (fun s => ‖s.val.2‖) (continuous_snd.comp continuous_subtype_val).norm.measurable.aestronglyMeasurable
    hCpos.le (by positivity) _ (fun q => (hb q).1) (fun q => (hb q).2)
  have he : (2 * C)⁻¹ * C = (1 / 2 : ℝ) := by field_simp; ring
  rw [he]
  norm_num

/-- Every continuous complex observable of polynomial growth in the anchor
passes through the constructed weak limit. This applies in particular to the
reconstructed loop observables once their continuity and growth are established. -/
theorem anchored_observable_limit_of_polynomial_bound
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState))
    (F : AnchoredCountingState → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : 0 ≤ C) (d : ℕ)
    (hb : ∀ s, ‖F s‖ ≤ C * (1 + ‖s.val.2‖) ^ d) :
    Integrable F (ν : Measure AnchoredCountingState) ∧
      Tendsto (fun N => ∫ ω, F (scaledAnchoredState spectrum E σ center process (r N) ω) ∂μ)
        atTop (𝓝 (∫ s, F s ∂(ν : Measure AnchoredCountingState))) := by
  have hx := measurable_scaledParticles spectrum E σ
  obtain ⟨M, hM⟩ := uniform_resolvent_moments_I_of_hierarchy μ β
    (scaledParticles spectrum E σ) center hx h (2 * d)
  apply hw.integral_complex_of_polynomial_growth
    (fun N => measurable_scaledAnchoredState spectrum E σ center process (r N))
    F hF (fun s => ‖s.val.2‖) C hC d
    (fun s => by simpa only [abs_norm] using hb s)
    (fun N => by simpa only [abs_norm] using
      (integrable_microscopicResolvent_norm_pow (hx (r N)) center (w := Complex.I) (by simp) (2 * d))) M
  intro N
  simpa only [abs_norm] using hM (r N)

end PolynomialWigner
