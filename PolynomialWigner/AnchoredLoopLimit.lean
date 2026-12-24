import PolynomialWigner.LoopEquations
import PolynomialWigner.AnchoredLawLimit

/-!
# Exact loop identities for actual subsequential laws

The limiting law is a law of genuine anchored counting configurations. Its
resolvents and extended interaction terms are continuous polynomial-growth
observables, so uniform integrability passes every finite loop equation to the
limit, including all repeated and mixed-half-plane parameters.
-/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

/-- Actual finite loop expectations converge to the corresponding reconstructed
expectations; integrability of the limit is part of the conclusion. -/
theorem anchored_loop_expectation_limit
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hweak : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState))
    {n : ℕ} {w : ℂ} {aux : Fin n → ℂ} (hw : w.im ≠ 0) (haux : ∀ a, (aux a).im ≠ 0) :
    Integrable (fun s => anchoredLoopIntegrand β s w aux) (ν : Measure AnchoredCountingState) ∧
      Tendsto (fun N => ∫ ω, loopIntegrand β (scaledParticles spectrum E σ (r N) ω)
        center w aux ∂μ) atTop
        (𝓝 (∫ s, anchoredLoopIntegrand β s w aux ∂(ν : Measure AnchoredCountingState))) := by
  obtain ⟨C, hC, hb⟩ := anchoredGrowth_loopIntegrand β hw haux
  obtain ⟨hi, hlim⟩ := anchored_observable_limit_of_polynomial_bound spectrum E σ center process h r ν hweak
    (fun s => anchoredLoopIntegrand β s w aux) (continuous_anchoredLoopIntegrand β hw haux)
    C hC (n + 2) hb
  refine ⟨hi, ?_⟩
  convert hlim using 1
  funext N
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun ω =>
    (anchoredLoopIntegrand_eq_finite β (scaledParticles spectrum E σ (r N) ω) center
      (process.configuration (r N) ω) (process.measure_eq (r N) ω) hw haux).symm)

/-- The full exact hierarchy follows from the quantitative hierarchy and the
actual weak subsequential law. No limiting loop equation is assumed. -/
theorem exactAnchoredHierarchy_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (hr : StrictMono r) (ν : ProbabilityMeasure AnchoredCountingState)
    (hweak : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) β := by
  intro n w hw aux haux
  obtain ⟨hi, hlim⟩ := anchored_loop_expectation_limit spectrum E σ center process h r ν hweak hw haux
  have hK : IsCompact ({w} ∪ Set.range aux) := isCompact_singleton.union (Set.finite_range aux).isCompact
  have hoff : ∀ z ∈ ({w} ∪ Set.range aux), z.im ≠ 0 := by
    intro z hz
    rcases hz with hz | ⟨a, rfl⟩
    · simpa only [Set.mem_singleton_iff.mp hz] using hw
    · exact haux a
  have hzero := (hierarchy_expectation_tendsto_zero μ β (scaledParticles spectrum E σ) center h
    hK hoff (Set.mem_union_left _ (Set.mem_singleton w)) aux
    (fun a => Set.mem_union_right _ (Set.mem_range_self a))).comp hr.tendsto_atTop
  exact ⟨hi, tendsto_nhds_unique hlim hzero⟩

/-- The hierarchy itself constructs a genuine state law with analytic resolvents,
an exact all-order hierarchy, and an exponential-square anchor moment. -/
theorem exists_exact_anchoredLaw_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center) :
    ∃ (ν : ProbabilityMeasure AnchoredCountingState) (r : ℕ → ℕ), StrictMono r ∧
      WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
        (ν : Measure AnchoredCountingState) ∧
      ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) β ∧
      ∃ t : ℝ, 0 < t ∧ Integrable (fun s : AnchoredCountingState => Real.exp (t * ‖s.val.2‖ ^ 2))
        (ν : Measure AnchoredCountingState) := by
  obtain ⟨ν, r, hr, hw⟩ := exists_anchoredLaw_subsequence_of_hierarchy spectrum E σ center process h
  exact ⟨ν, r, hr, hw, exactAnchoredHierarchy_of_hierarchy spectrum E σ center process h r hr ν hw,
    anchored_anchor_exp_sq_of_hierarchy spectrum E σ center process h r hr ν hw⟩

end PolynomialWigner
