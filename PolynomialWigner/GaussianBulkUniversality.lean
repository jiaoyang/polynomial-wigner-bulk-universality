import PolynomialWigner.GaussianBulkLimit

/-! Identification of every β=2 hierarchy limit with the actual GUE bulk
reference constructed by Gaussian integration by parts. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

/-- The target is the actual full GUE bulk limit, not an unspecified law
satisfying the same equations. -/
theorem weakLawConverges_gaussian_unitary_bulk_of_hierarchy
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles L E σ) center) :
    WeakLawConverges μ (scaledAnchoredState L E σ center process)
      ((gaussianBulkReference .two).law : Measure AnchoredCountingState) := by
  obtain ⟨a,ha,he⟩ := (gaussianBulkReference .two).exponentialSquare
  exact weakLawConverges_of_exactHierarchy_two L E σ center process h
    (gaussianBulkReference .two).law (gaussianBulkReference .two).hierarchy ha he

theorem vagueLawConverges_gaussian_unitary_bulk_of_hierarchy
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration
      ((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure) :=
  vagueLawConverges_anchoredCountingLaw L E σ center process id (gaussianBulkReference .two).law
    (weakLawConverges_gaussian_unitary_bulk_of_hierarchy L E σ center process h)

/-- With the measurable polynomial spectrum and counting process constructed
internally, the finite hierarchy has a concrete Gaussian universality target. -/
theorem canonical_vagueLawConverges_gaussian_unitary_bulk_of_hierarchy
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k .two Ω μ) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (E σ center : ℝ)
    (h : ApproximateHierarchy μ .two
      (scaledParticles (canonicalSpectralRealization W p hp) E σ) center) :
    VagueLawConverges μ (canonicalScaledProcess (canonicalSpectralRealization W p hp) E σ).configuration
      ((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure) :=
  vagueLawConverges_gaussian_unitary_bulk_of_hierarchy (canonicalSpectralRealization W p hp)
    E σ center (canonicalScaledProcess (canonicalSpectralRealization W p hp) E σ) h

end PolynomialWigner
