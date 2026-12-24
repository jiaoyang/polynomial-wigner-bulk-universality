import PolynomialWigner.AbsoluteHierarchyCharacterization

/-! Absolute-error orthogonal hierarchy characterization and actual full GOE
bulk convergence, using the pinned Bourgade--Huang characterization. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace PolynomialWigner

/-- Absolute vanishing hierarchy errors characterize the actual orthogonal bulk
law for arbitrary random Nevanlinna counting functions. Pointwise vanishing
already suffices, hence so does the article's locally uniform assumption. -/
theorem absolute_error_orthogonal_characterization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → AnchoredCountingState) (hX : ∀N,Measurable (X N))
    (hm : ∀N q : ℕ,Integrable (fun ω => ‖(X N ω).val.2‖^q) μ)
    (h : VanishingAnchoredHierarchy μ .one X) :
    WeakLawConverges μ X ((gaussianBulkReference .one).law : Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        ((gaussianBulkReference .one).countingLaw : Measure LocalCountingMeasure) :=
  imported_absolute_error_hierarchy_characterization μ .one X hX hm h

theorem absolute_error_hierarchy_characterization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) (hX : ∀N,Measurable (X N))
    (hm : ∀N q : ℕ,Integrable (fun ω => ‖(X N ω).val.2‖^q) μ)
    (h : VanishingAnchoredHierarchy μ β X) :
    WeakLawConverges μ X ((gaussianBulkReference β).law : Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) :=
  imported_absolute_error_hierarchy_characterization μ β X hX hm h

theorem vanishingAnchoredHierarchy_of_approximateHierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ β (scaledParticles L E σ) center) :
    VanishingAnchoredHierarchy μ β (scaledAnchoredState L E σ center process) := by
  intro n w hw aux haux
  have hK : IsCompact ({w} ∪ Set.range aux) := isCompact_singleton.union (Set.finite_range aux).isCompact
  have hoff : ∀z∈({w} ∪ Set.range aux),z.im≠0 := by
    intro z hz
    rcases hz with hz | ⟨j,rfl⟩
    · simpa only [Set.mem_singleton_iff.mp hz] using hw
    · exact haux j
  have ht := hierarchy_expectation_tendsto_zero μ β (scaledParticles L E σ) center h hK hoff
    (Set.mem_union_left _ (Set.mem_singleton w)) aux
    (fun j => Set.mem_union_right _ (Set.mem_range_self j))
  convert ht using 1
  ext N
  apply integral_congr_ae
  exact Eventually.of_forall (fun ω => anchoredLoopIntegrand_eq_finite β
    (scaledParticles L E σ N ω) center (process.configuration N ω)
    (process.measure_eq N ω) hw haux)

theorem weakLawConverges_gaussian_bulk_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ β (scaledParticles L E σ) center) :
    WeakLawConverges μ (scaledAnchoredState L E σ center process)
      ((gaussianBulkReference β).law : Measure AnchoredCountingState) := by
  exact (absolute_error_hierarchy_characterization μ β
    (scaledAnchoredState L E σ center process)
    (measurable_scaledAnchoredState L E σ center process)
    (fun N q => integrable_microscopicResolvent_norm_pow
      (measurable_scaledParticles L E σ N) center (w:=Complex.I) (by simp) q)
    (vanishingAnchoredHierarchy_of_approximateHierarchy L E σ center process h)).1

theorem vagueLawConverges_gaussian_bulk_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ β (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration
      ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) :=
  anchored_sequence_vagueLawConverges μ (scaledAnchoredState L E σ center process)
    (gaussianBulkReference β).law (weakLawConverges_gaussian_bulk_of_hierarchy L E σ center process h)

theorem gaussian_orthogonal_bulk_converges :
    WeakLawConverges (gaussianBulkMeasure .one)
      (scaledAnchoredState (gaussianBulkSpectrum .one) 0 1 0 (gaussianBulkProcess .one))
      ((gaussianBulkReference .one).law : Measure AnchoredCountingState) := by
  letI := gaussianBulkMeasure_probability .one
  exact weakLawConverges_gaussian_bulk_of_hierarchy (gaussianBulkSpectrum .one) 0 1 0
    (gaussianBulkProcess .one) (gaussian_bulk_approximateHierarchy .one)

theorem gaussian_orthogonal_bulk_vague_converges :
    VagueLawConverges (gaussianBulkMeasure .one) (gaussianBulkProcess .one).configuration
      ((gaussianBulkReference .one).countingLaw : Measure LocalCountingMeasure) := by
  letI := gaussianBulkMeasure_probability .one
  exact vagueLawConverges_gaussian_bulk_of_hierarchy (gaussianBulkSpectrum .one) 0 1 0
    (gaussianBulkProcess .one) (gaussian_bulk_approximateHierarchy .one)

end PolynomialWigner
