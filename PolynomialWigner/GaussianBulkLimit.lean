import PolynomialWigner.GaussianFiniteLoopNormalization

/-! Construction of the Gaussian bulk reference from the actual GOE/GUE
matrices. The finite hierarchy is proved by Gaussian integration by parts;
no local-law event or preassigned limiting point-process law is assumed. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory
namespace PolynomialWigner

theorem gaussian_bulk_approximateHierarchy (β : Beta) :
    ApproximateHierarchy (gaussianBulkMeasure β) β
      (scaledParticles (gaussianBulkSpectrum β) 0 1) 0 :=
  (gaussian_finite_loop_identity β).approximateHierarchy (gaussianBulkMeasure β) β
    (scaledParticles (gaussianBulkSpectrum β) 0 1) 0
    (measurable_scaledParticles (gaussianBulkSpectrum β) 0 1)

theorem gaussian_bulk_loop_residual (β : Beta) (n : ℕ) (K : Set ℂ)
    (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) :
    ∃B : ℝ,0≤B ∧ ∀N,0<N → ∀w∈K,∀aux : Fin n → ℂ,(∀a,aux a∈K) →
      ‖∫ω,loopIntegrand β (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) 0 w aux
        ∂gaussianBulkMeasure β‖≤B/(N:ℝ) :=
  gaussian_loop_residual_bound (gaussianBulkMeasure β) β
    (scaledParticles (gaussianBulkSpectrum β) 0 1) 0
    (measurable_scaledParticles (gaussianBulkSpectrum β) 0 1)
    (gaussian_finite_loop_identity β) n K hK hoff

theorem gaussian_bulk_resolvent_moments (β : Beta) (K : Set ℂ)
    (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (q : ℕ) :
    ∃C : ℝ,∀N,∀w∈K,(∫ω,‖microscopicResolvent
      (scaledParticles (gaussianBulkSpectrum β) 0 1 N ω) 0 w‖^q ∂gaussianBulkMeasure β)≤C :=
  uniform_resolvent_moments_of_gaussian_loop (gaussianBulkMeasure β) β
    (scaledParticles (gaussianBulkSpectrum β) 0 1) 0
    (measurable_scaledParticles (gaussianBulkSpectrum β) 0 1)
    (gaussian_finite_loop_identity β) K hK hoff q

/-- An actual subsequential Gaussian bulk limit exists for either symmetry
class, with its exact anchored hierarchy and all local count moments. -/
theorem gaussianBulkReference_nonempty (β : Beta) : Nonempty (GaussianBulkReference β) :=
  exists_gaussianBulkReference β (gaussian_bulk_approximateHierarchy β)

/-- A reference chosen among the proved actual Gaussian subsequential limits. -/
def gaussianBulkReference (β : Beta) : GaussianBulkReference β :=
  Classical.choice (gaussianBulkReference_nonempty β)

/-- The GUE bulk process converges along the entire sequence of matrix sizes. -/
theorem gaussian_unitary_bulk_converges :
    WeakLawConverges (gaussianBulkMeasure .two)
      (scaledAnchoredState (gaussianBulkSpectrum .two) 0 1 0 (gaussianBulkProcess .two))
      ((gaussianBulkReference .two).law : Measure AnchoredCountingState) :=
  (gaussianBulkReference .two).gue_full_convergence (gaussian_bulk_approximateHierarchy .two)

theorem gaussian_unitary_bulk_vague_converges :
    VagueLawConverges (gaussianBulkMeasure .two) (gaussianBulkProcess .two).configuration
      ((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure) :=
  (gaussianBulkReference .two).gue_vague_full_convergence (gaussian_bulk_approximateHierarchy .two)

theorem gaussian_unitary_bulk_mean_measure :
    meanCountingMeasure ((gaussianBulkReference .two).law : Measure AnchoredCountingState)=
      ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℝ) :=
  (gaussianBulkReference .two).gue_meanCountingMeasure

theorem gaussian_unitary_bulk_expected_count {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ξ,ξ.measure A ∂((gaussianBulkReference .two).countingLaw : Measure LocalCountingMeasure))=
      ENNReal.ofReal Real.pi⁻¹*volume A :=
  (gaussianBulkReference .two).gue_lintegral_count hA

end PolynomialWigner
