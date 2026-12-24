import PolynomialWigner.AnchoredLoopLimit
import PolynomialWigner.CountingEvaluation
import PolynomialWigner.AnchoredHierarchyUniqueness

/-! # Full convergence from the approximate β = 2 hierarchy

Every subsequence has a further weak limit by actual counting/anchor tightness.
The quantitative hierarchy passes to each such limit, whose exponential-square
anchor moment is proved by moment transfer. Uniqueness of the exact hierarchy
therefore upgrades subsequential convergence to convergence of the full sequence.
-/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

lemma UniformCountMoments.comp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : ℕ → Ω → LocalCountingMeasure}
    (h : UniformCountMoments μ ξ) (r : ℕ → ℕ) :
    UniformCountMoments μ (fun N => ξ (r N)) := by
  intro a b q
  obtain ⟨hi,C,hC⟩ := h a b q
  exact ⟨fun N => hi (r N),C,fun N => hC (r N)⟩

/-- Actual subsequential compactness is preserved after any reindexing. The
finite-particle dimension remains the original index `r N`. -/
theorem exists_anchoredLaw_subsubsequence_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) :
    ∃ (ν : ProbabilityMeasure AnchoredCountingState) (s : ℕ → ℕ), StrictMono s ∧
      WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r (s N)))
        (ν : Measure AnchoredCountingState) := by
  letI : MetricSpace JointCountingState := TopologicalSpace.metrizableSpaceMetric JointCountingState
  have hx := measurable_scaledParticles spectrum E σ
  obtain ⟨C,hC⟩ := uniform_resolvent_moments_I_of_hierarchy μ β
    (scaledParticles spectrum E σ) center hx h 2
  obtain ⟨ν,s,hs,hw⟩ := exists_joint_subsequence_of_moments
    (fun N => process.configuration (r N))
    (fun N ω => microscopicResolvent (scaledParticles spectrum E σ (r N) ω) center Complex.I)
    (fun N => process.measurable_configuration (r N))
    (fun N => measurable_microscopicResolvent (hx (r N)) center (by simp))
    (UniformCountMoments.comp (uniformCountMoments_of_hierarchy spectrum E σ center process h) r)
    (fun N => integrable_microscopicResolvent_norm_pow (hx (r N)) center (by simp) 2)
    C (fun N => hC (r N))
  have hw' : WeakLawConverges μ (fun N ω =>
      (scaledAnchoredState spectrum E σ center process (r (s N)) ω).val)
      (ν : Measure JointCountingState) := hw
  have hvalid := ae_validAnchoredCountingState_of_joint_limit spectrum E σ center process (r ∘ s) ν hw'
  have hf : MeasurableEmbedding (Subtype.val : AnchoredCountingState → JointCountingState) :=
    MeasurableEmbedding.subtype_coe isClosed_validAnchoredCountingState.measurableSet
  have hν : (ν : Measure JointCountingState)
      (Set.range (Subtype.val : AnchoredCountingState → JointCountingState))ᶜ = 0 := by
    have hrange : Set.range (Subtype.val : AnchoredCountingState → JointCountingState) =
        {p | ValidAnchoredCountingState p} := by ext p; simp
    rw [hrange]
    exact ae_iff.mp hvalid
  refine ⟨embeddingPullbackLaw hf ν hν,s,hs,?_⟩
  exact WeakLawConverges.lift_embedding
    (fun N => measurable_scaledAnchoredState spectrum E σ center process (r (s N)))
    Topology.IsEmbedding.subtypeVal hf ν hν hw'

/-- Every subsequence has a further genuine limit satisfying the exact
hierarchy and a positive exponential-square anchor moment. -/
theorem exists_exact_anchoredLaw_subsubsequence_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (r : ℕ → ℕ) (hr : StrictMono r) :
    ∃ (ν : ProbabilityMeasure AnchoredCountingState) (s : ℕ → ℕ), StrictMono s ∧
      WeakLawConverges μ (fun N => scaledAnchoredState spectrum E σ center process (r (s N)))
        (ν : Measure AnchoredCountingState) ∧
      ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) β ∧
      ∃ t : ℝ,0<t ∧ Integrable (fun s : AnchoredCountingState => Real.exp (t*‖s.val.2‖^2))
        (ν : Measure AnchoredCountingState) := by
  obtain ⟨ν,s,hs,hw⟩ := exists_anchoredLaw_subsubsequence_of_hierarchy spectrum E σ center process h r
  exact ⟨ν,s,hs,hw,
    exactAnchoredHierarchy_of_hierarchy spectrum E σ center process h (r ∘ s) (hr.comp hs) ν hw,
    anchored_anchor_exp_sq_of_hierarchy spectrum E σ center process h (r ∘ s) (hr.comp hs) ν hw⟩

/-- The approximate β = 2 hierarchy forces full weak convergence to any exact
hierarchy law with an exponential-square anchor moment. -/
theorem weakLawConverges_of_exactHierarchy_two
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles spectrum E σ) center)
    (ν : ProbabilityMeasure AnchoredCountingState)
    (hh : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν) :
    WeakLawConverges μ (scaledAnchoredState spectrum E σ center process)
      (ν : Measure AnchoredCountingState) := by
  intro F
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨t,ht,hrt⟩ := strictMono_subseq_of_tendsto_atTop hr
  obtain ⟨ν',s,hs,hw,hh',b,hb,he'⟩ := exists_exact_anchoredLaw_subsubsequence_of_hierarchy
    spectrum E σ center process h (r ∘ t) hrt
  have heq := anchored_law_eq_of_exactHierarchy_two ν' ν hh' hh hb ha he' he
  subst ν'
  exact ⟨t ∘ s,hw F⟩

/-- An exact limiting law is constructed and the entire sequence converges to
it; existence and convergence are conclusions of the approximate hierarchy. -/
theorem exists_anchoredLaw_full_convergence_of_hierarchy_two
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles spectrum E σ) center) :
    ∃ ν : ProbabilityMeasure AnchoredCountingState,
      WeakLawConverges μ (scaledAnchoredState spectrum E σ center process)
        (ν : Measure AnchoredCountingState) ∧
      ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two ∧
      ∃ t : ℝ,0<t ∧ Integrable (fun s : AnchoredCountingState => Real.exp (t*‖s.val.2‖^2))
        (ν : Measure AnchoredCountingState) := by
  obtain ⟨ν,r,hr,hw,hh,t,ht,he⟩ := exists_exact_anchoredLaw_of_hierarchy spectrum E σ center process h
  exact ⟨ν,weakLawConverges_of_exactHierarchy_two spectrum E σ center process h ν hh ht he,hh,t,ht,he⟩

/-- Projection gives full vague convergence of the actual scaled point process. -/
theorem vagueLawConverges_of_exactHierarchy_two
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles spectrum E σ) center)
    (ν : ProbabilityMeasure AnchoredCountingState)
    (hh : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν) :
    VagueLawConverges μ process.configuration
      (anchoredCountingLaw ν : Measure LocalCountingMeasure) :=
  vagueLawConverges_anchoredCountingLaw spectrum E σ center process id ν
    (weakLawConverges_of_exactHierarchy_two spectrum E σ center process h ν hh ha he)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  UniformCountMoments.comp)
end BourgadeHuang
