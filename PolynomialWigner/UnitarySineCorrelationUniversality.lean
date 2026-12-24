import PolynomialWigner.SineFactorialDensity
import PolynomialWigner.ProvedUnitaryCorrelationUniversality

/-! The original unitary Wigner model has the literal sine-kernel correlation
limits at every regular bulk energy outside a polynomial-dependent finite set. -/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem unitaryGaussianTarget_factorialExpectation {q : ℕ}
    (φ : C((Fin q→ℝ),ℝ)) (hφ : HasCompactSupport φ) :
    unitaryGaussianTarget.factorialExpectation q φ =
      ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) := by
  have hm := unitaryGaussianTarget.aestronglyMeasurable_factorialIntegral φ hφ
  change AEStronglyMeasurable (factorialIntegral φ)
    (Measure.map (fun s : AnchoredCountingState=>s.val.1)
      ((gaussianBulkReference .two).law : Measure AnchoredCountingState)) at hm
  change (∫ξ,factorialIntegral φ ξ ∂Measure.map
    (fun s : AnchoredCountingState=>s.val.1)
    ((gaussianBulkReference .two).law : Measure AnchoredCountingState)) = _
  have hp : Measurable (fun s : AnchoredCountingState=>s.val.1) := measurable_fst.comp measurable_subtype_coe
  exact (integral_map hp.aemeasurable hm).trans
    (gaussian_bulk_reference_sine_density (q:=q) ⟨φ,hφ⟩).2

/-- A direct sine-correlation limit from the already proved hierarchy, with
all compact continuous test functions and all orders included. -/
theorem unitary_sine_correlation_of_hierarchy
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles L E σ) center)
    (q : ℕ) (φ : (Fin q→ℝ)→ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun N=>∫ω,factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (nhds (∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)))) := by
  have hc := (unitary_universality_of_hierarchy L E σ center process h).2 q φ hφ hs
  have heq : unitaryGaussianTarget.factorialExpectation q φ =
      ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) :=
    unitaryGaussianTarget_factorialExpectation ⟨φ,hφ⟩ hs
  rwa [heq] at hc

/-- The full original-model unitary bulk statement with the limiting
correlations identified explicitly as sine-kernel determinants. -/
theorem noncomposite_unitary_sine_correlation_universality
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0<fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k .two Ω μ),
      VagueLawConverges μ
        (canonicalScaledProcess (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E)).configuration unitaryGaussianTarget.law ∧
      ∀(q : ℕ) (φ : (Fin q→ℝ)→ℝ),Continuous φ → HasCompactSupport φ →
        Tendsto (fun N=>∫ω,factorialStatistic
          (scaledParticles (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E) N ω) φ ∂μ)
          atTop (nhds (∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)))) := by
  obtain ⟨T,hT,h⟩ := noncomposite_unitary_universality.{u} p hp hnc hncmp
  refine ⟨T,hT,?_⟩
  intro E hE hρ Ω _ μ _ W
  obtain ⟨hv,hc⟩ := h E hE hρ Ω μ W
  refine ⟨hv,?_⟩
  intro q φ hφ hs
  have ht := hc q φ hφ hs
  have heq : unitaryGaussianTarget.factorialExpectation q φ =
      ∫x : Fin q→ℝ,φ x*Matrix.det (fun i j=>sineKernel (x i) (x j)) :=
    unitaryGaussianTarget_factorialExpectation ⟨φ,hφ⟩ hs
  rwa [heq] at ht

end PolynomialWigner
