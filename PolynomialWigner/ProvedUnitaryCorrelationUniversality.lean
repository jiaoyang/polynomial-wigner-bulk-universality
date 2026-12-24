import PolynomialWigner.ProvedUnitaryUniversality
import PolynomialWigner.UnitaryGaussianTarget
import PolynomialWigner.FactorialTopology

/-! Point-process and all-order factorial-correlation universality for every
original unitary Wigner input and every noncomposite self-adjoint polynomial.
The actual Gaussian limit, its simplicity, and all local counting moments are
constructed internally. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem unitary_universality_of_hierarchy
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration unitaryGaussianTarget.law ∧
      CorrelationConverges L E σ unitaryGaussianTarget := by
  have hv := vagueLawConverges_gaussian_unitary_bulk_of_hierarchy L E σ center process h
  exact ⟨hv,vagueLawConverges_correlationConverges L E σ process unitaryGaussianTarget hv
    (uniformCountMoments_of_hierarchy L E σ center process h)⟩

theorem minimal_unitary_universality
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k .two Ω μ)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E b) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma).configuration
      unitaryGaussianTarget.law ∧
      CorrelationConverges (canonicalSpectralRealization W p hp) E b.sigma unitaryGaussianTarget := by
  have hh := W.minimal_approximateHierarchy p hp b₀ hNil hb hr ho hs B hnc
    (canonicalSpectralRealization W p hp) E b hreg
    (by intro h; cases h) (by intro h; cases h)
  exact unitary_universality_of_hierarchy (canonicalSpectralRealization W p hp)
    E b.sigma b.center (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma) hh

/-- The finite exceptional set depends only on the polynomial. The conclusion
includes every compact continuous factorial test, at every order, and uses the
article's normalization `N π ρ(E)`. -/
theorem noncomposite_unitary_universality
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k .two Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration unitaryGaussianTarget.law ∧
        CorrelationConverges (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E) unitaryGaussianTarget := by
  classical
  obtain ⟨b₀,hNil,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
  obtain ⟨A⟩ := minimalFockSchurRealization_deterministicData p hp hnc b₀ hNil hb hr ho hs B
  obtain ⟨T,hT,hAT,_,hR⟩ := A.noncomposite_regularAt_outside_finite_set hncmp
  refine ⟨T,hT,?_⟩
  intro E hE hρ Ω _ μ _ W
  have hreg := (hR E hE hρ).2
  have hσ : (physicalBoundaryData D E).sigma = Real.pi*fockSpectralDensity p hp E :=
    (A.physical_boundary E (fun ha => hE (hAT ha)) hρ).2.1
  have hh := minimal_unitary_universality W p hp hnc b₀ hNil hb hr ho hs B
    E (physicalBoundaryData D E) hreg
  rw [←hσ]
  exact hh

end PolynomialWigner
