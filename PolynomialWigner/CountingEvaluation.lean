import PolynomialWigner.LoopEquations
import PolynomialWigner.AnchoredLawLimit

/-!
# Measurable compact counts and moments of the constructed limit

Compact-set masses are upper semicontinuous for the vague topology. In an
anchored Nevanlinna state the weighted-mass inequality bounds each compact
count by the anchor, so the actual limiting law has all local count moments.
-/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem anchored_compact_count_moments_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState))
    {K : Set ℝ} (hK : IsCompact K) (q : ℕ) :
    Integrable (fun s : AnchoredCountingState => (s.val.1.measure K).toReal ^ q)
      (ν : Measure AnchoredCountingState) :=
  integrable_compact_count_pow_of_anchor_moment (ν : Measure AnchoredCountingState) hK q
    (anchored_anchor_moments_of_hierarchy spectrum E σ center process h r ν hw q).1

theorem vagueLawConverges_anchoredCountingLaw
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) :
    VagueLawConverges μ (fun N => process.configuration (r N))
      (anchoredCountingLaw ν : Measure LocalCountingMeasure) := by
  intro F
  have hh := hw (F.compContinuous ⟨fun s => s.val.1, continuous_fst.comp continuous_subtype_val⟩)
  have he : (∫ c, F c ∂(anchoredCountingLaw ν : Measure LocalCountingMeasure)) =
      ∫ s, F s.val.1 ∂(ν : Measure AnchoredCountingState) :=
    integral_map (measurable_fst.comp measurable_subtype_coe).aemeasurable
      F.continuous.aestronglyMeasurable
  rw [he]
  exact hh

theorem anchoredCountingLaw_compact_count_moments
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState))
    {K : Set ℝ} (hK : IsCompact K) (q : ℕ) :
    Integrable (fun c : LocalCountingMeasure => (c.measure K).toReal ^ q)
      (anchoredCountingLaw ν : Measure LocalCountingMeasure) := by
  apply (integrable_map_measure
    ((LocalCountingMeasure.measurable_compact_count hK).pow_const q).aestronglyMeasurable
    (measurable_fst.comp measurable_subtype_coe).aemeasurable).mpr
  exact anchored_compact_count_moments_of_hierarchy spectrum E σ center process h r ν hw hK q

theorem anchoredCountingLaw_compact_count_exp_sq
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (hr : StrictMono r) (ν : ProbabilityMeasure AnchoredCountingState)
    (hw : WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r N))
      (ν : Measure AnchoredCountingState)) {K : Set ℝ} (hK : IsCompact K) :
    ∃ t : ℝ, 0 < t ∧ Integrable (fun c : LocalCountingMeasure => Real.exp (t * (c.measure K).toReal ^ 2))
      (anchoredCountingLaw ν : Measure LocalCountingMeasure) := by
  obtain ⟨t, ht, hi⟩ := anchored_anchor_exp_sq_of_hierarchy spectrum E σ center process h r hr ν hw
  obtain ⟨u, hu, hcount⟩ := integrable_exp_sq_compact_count_of_anchor (ν : Measure AnchoredCountingState) hK ht hi
  refine ⟨u, hu, ?_⟩
  apply (integrable_map_measure
    (((LocalCountingMeasure.measurable_compact_count hK).pow_const 2).const_mul u).exp.aestronglyMeasurable
    (measurable_fst.comp measurable_subtype_coe).aemeasurable).mpr
  exact hcount

end PolynomialWigner
