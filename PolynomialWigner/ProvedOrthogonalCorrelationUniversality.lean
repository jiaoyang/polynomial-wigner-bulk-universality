import PolynomialWigner.ProvedOrthogonalUniversality
import PolynomialWigner.OrthogonalGaussianTarget
import PolynomialWigner.FactorialTopology

/-! Point-process and all-order factorial-correlation universality for every
original orthogonal Wigner input and every real noncomposite self-adjoint polynomial.
The actual Gaussian limit, its simplicity, and all local counting moments are
constructed internally. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem orthogonal_universality_of_hierarchy
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .one Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ .one (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration orthogonalGaussianTarget.law ∧
      CorrelationConverges L E σ orthogonalGaussianTarget := by
  have hv := vagueLawConverges_gaussian_bulk_of_hierarchy L E σ center process h
  exact ⟨hv,vagueLawConverges_correlationConverges L E σ process orthogonalGaussianTarget hv
    (uniformCountMoments_of_hierarchy L E σ center process h)⟩

theorem minimal_orthogonal_universality
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k .one Ω μ)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (hB : ∀i,∃w,B i=descriptorProjectedWord
      (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E b) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma).configuration
      orthogonalGaussianTarget.law ∧
      CorrelationConverges (canonicalSpectralRealization W p hp) E b.sigma orthogonalGaussianTarget := by
  have hh := W.minimal_approximateHierarchy p hp b₀ hNil hb hr ho hs B hnc
    (canonicalSpectralRealization W p hp) E b hreg
    (fun _ => hreal) (fun _ => hB)
  exact orthogonal_universality_of_hierarchy (canonicalSpectralRealization W p hp)
    E b.sigma b.center (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma) hh

/-- The finite exceptional set depends only on the polynomial. The conclusion
includes every compact continuous factorial test, at every order, and uses the
article's normalization `N π ρ(E)`. -/
theorem noncomposite_orthogonal_universality
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k .one Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration orthogonalGaussianTarget.law ∧
        CorrelationConverges (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E) orthogonalGaussianTarget := by
  classical
  obtain ⟨b₀,hNil,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  obtain ⟨B,hB,_,_⟩ := exists_real_polynomialMinimalPencil_basis p hp hreal b₀ hNil hb hr hs
  let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
  obtain ⟨A⟩ := minimalFockSchurRealization_deterministicData p hp hnc b₀ hNil hb hr ho hs B
  obtain ⟨T,hT,hAT,_,hR⟩ := A.noncomposite_regularAt_outside_finite_set hncmp
  refine ⟨T,hT,?_⟩
  intro E hE hρ Ω _ μ _ W
  have hreg := (hR E hE hρ).2
  have hσ : (physicalBoundaryData D E).sigma = Real.pi*fockSpectralDensity p hp E :=
    (A.physical_boundary E (fun ha => hE (hAT ha)) hρ).2.1
  have hh := minimal_orthogonal_universality W p hp hreal hnc b₀ hNil hb hr ho hs B hB
    E (physicalBoundaryData D E) hreg
  rw [←hσ]
  exact hh

end PolynomialWigner
