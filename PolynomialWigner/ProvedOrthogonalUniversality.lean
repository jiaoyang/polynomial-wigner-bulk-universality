import PolynomialWigner.MinimalProvedHierarchy
import PolynomialWigner.OrthogonalHierarchyConvergence
import PolynomialWigner.RealMinimalAssembly
import PolynomialWigner.ProvedUnitaryUniversality

/-! Fixed-energy point-process universality in the orthogonal symmetry class,
with all local laws and the approximate hierarchy proved internally. The
target is the actual full GOE bulk limit. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem minimal_orthogonal_vague_universality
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
      ((gaussianBulkReference .one).countingLaw : Measure LocalCountingMeasure) := by
  have hh := W.minimal_approximateHierarchy p hp b₀ hNil hb hr ho hs B hnc
    (canonicalSpectralRealization W p hp) E b hreg
    (fun _ => hreal) (fun _ => hB)
  exact vagueLawConverges_gaussian_bulk_of_hierarchy (canonicalSpectralRealization W p hp)
    E b.sigma b.center (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma) hh

/-- The exceptional set is chosen before the probability space or entry law.
Every positive-density energy outside it has the actual GOE bulk limit, at
the article's scale `N π ρ(E)`, for every original orthogonal Wigner input. -/
theorem noncomposite_orthogonal_vague_universality
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hreal : RealCoefficients p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k .one Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration
          ((gaussianBulkReference .one).countingLaw : Measure LocalCountingMeasure) := by
  classical
  obtain ⟨b₀,hNil,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  obtain ⟨B,hB,_,_⟩ := exists_real_polynomialMinimalPencil_basis p hp hreal b₀ hNil hb hr hs
  let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
  obtain ⟨A⟩ := minimalFockSchurRealization_deterministicData p hp hnc b₀ hNil hb hr ho hs B
  obtain ⟨T,hT,hAT,_,hR⟩ := A.noncomposite_regularAt_outside_finite_set hncmp
  refine ⟨T,hT,?_⟩
  intro E hE hρ Ω _ μ _ W
  have hreg := (hR E hE hρ).2
  have hσ := (A.physical_boundary E (fun ha => hE (hAT ha)) hρ).2.1
  have hh := minimal_orthogonal_vague_universality W p hp hreal hnc b₀ hNil hb hr ho hs B hB
    E (physicalBoundaryData D E) hreg
  have hσ' : (physicalBoundaryData D E).sigma = Real.pi*fockSpectralDensity p hp E := hσ
  rw [←hσ']
  exact hh

/-- Both original Wigner symmetry classes have the actual Gaussian bulk point
process, with only the article's real-coefficient restriction in the real class. -/
theorem noncomposite_vague_universality
    (β : Beta) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hreal : β=.one → RealCoefficients p) (hnc : Nonconstant p) (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration
          ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) := by
  cases β with
  | one => exact noncomposite_orthogonal_vague_universality p hp (hreal rfl) hnc hncmp
  | two => exact noncomposite_unitary_vague_universality p hp hnc hncmp

end PolynomialWigner
