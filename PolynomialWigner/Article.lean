import PolynomialWigner.ComplexBulkUniversality
import PolynomialWigner.RealMinimalAssembly
import PolynomialWigner.LoopEquationsCharacterization

/-! Main-result correspondence with the supplied 35-page rewrite dated
30 October 2026. The Wigner estimates use the earlier formalization's
alternate proof route; see COVERAGE.md. These wrappers retain all hypotheses
and use the existing proved statements, rather than assuming their conclusions. -/

noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

/-- Theorem 1.4: one polynomial-dependent finite exceptional set, actual
Wigner eigenvalues, Nπρ(E) scaling, vague convergence and every real compact
continuous factorial test. The target is the Gaussian bulk limit. -/
theorem polynomial_wigner_theorem_1_4
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀(β : Beta), (β=.one → RealCoefficients p) →
      ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration (gaussianTarget β).law ∧
        CorrelationConverges (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) :=
  noncomposite_bulk_universality p hp hnc hncmp

/-- The complex-valued test version of Theorem 1.4. -/
theorem polynomial_wigner_theorem_1_4_complex
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀(β : Beta), (β=.one → RealCoefficients p) →
      ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration (gaussianTarget β).law ∧
        ComplexCorrelationConverges (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) :=
  noncomposite_complex_bulk_universality p hp hnc hncmp

/-- Theorem 1.5 for a polynomial Schur realization at a regular energy.
The real-pencil requirements in the orthogonal class are explicit. -/
theorem polynomial_wigner_theorem_1_5
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    {β : Beta} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp)
        E (Real.pi*fockSpectralDensity p hp E)).configuration (gaussianTarget β).law ∧
      CorrelationConverges (canonicalSpectralRealization W p hp)
        E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) :=
  polynomialSchur_density_normalized_bulk_universality W S hp E b hreg hreal hK0 hK


/-- Theorem 1.6 of the 30 October 2026 rewrite, in existence form: one
minimal physical linearization and one finite exceptional set can be chosen
from the polynomial. The regularity conclusion concerns that same pencil
and its actual polynomial spectral law at every remaining bulk energy.
This does not assert generic mixed stability for arbitrary nonminimal pencils. -/
theorem polynomial_wigner_theorem_1_6
    {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p)
    (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧
      d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      (∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
        ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
      ∃ T : Set ℝ, T.Finite ∧
        ∀ E ∉ T, 0 < fockSpectralDensity p hp E →
          RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨d, L, D, A, T, hT, _hAT, _hi, hreg⟩ :=
    exists_minimal_deterministic_assembly_noncomposite p hp hnc hncmp
  exact ⟨d, L, D, A.realizes, A.minimal_dimension, A.stieltjes,
    T, hT, fun E hE hρ => (hreg E hE hρ).2⟩

/-- The real-coefficient case of Theorem 1.6: the same conclusion can be
obtained using real symmetric pencil coefficients, as needed for β = 1. -/
theorem polynomial_wigner_theorem_1_6_real
    {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p)
    (hreal : RealCoefficients p)
    (hnc : Nonconstant p)
    (hncmp : Noncomposite p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧
      d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      (∀ i j, star (L.K₀ i j) = L.K₀ i j) ∧
      (∀ r i j, star (L.K r i j) = L.K r i j) ∧
      (∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
        ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
      ∃ T : Set ℝ, T.Finite ∧
        ∀ E ∉ T, 0 < fockSpectralDensity p hp E →
          RegularAt D E (physicalBoundaryData D E) := by
  obtain ⟨d, L, D, A, hK₀, hK, _hKt, T, hT, _hAT, _hi, hreg⟩ :=
    exists_minimal_real_deterministic_assembly_noncomposite p hp hreal hnc hncmp
  exact ⟨d, L, D, A.realizes, A.minimal_dimension, hK₀, hK, A.stieltjes,
    T, hT, fun E hE hρ => (hreg E hE hρ).2⟩


/-- Theorem 7.1, using the imported loop-equation characterization. The
pointwise vanishing-error hypothesis is weaker than the paper's compact-uniform
hypothesis; natural-order moments at i are implied by its off-real moments.
The target is exactly the dependency's Gaussian-beta scaling-limit law. -/
theorem polynomial_wigner_theorem_7_1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β : Beta) (X : ℕ → Ω → AnchoredCountingState) (hX : ∀ N, Measurable (X N))
    (hm : ∀ N q : ℕ, Integrable (fun ω => ‖(X N ω).val.2‖ ^ q) μ)
    (h : VanishingAnchoredHierarchy μ β X) :
    WeakLawConverges μ X
        (BourgadeHuang.RationalBulk.sineBetaAnchoredLaw (betaRational β) (betaRational_pos β) :
          Measure AnchoredCountingState) ∧
      VagueLawConverges μ (fun N ω => (X N ω).val.1)
        (BourgadeHuang.RationalBulk.sineBetaLaw (betaRational β) (betaRational_pos β) :
          Measure LocalCountingMeasure) :=
  imported_loop_equations_characterization μ β X hX hm h

end PolynomialWigner
