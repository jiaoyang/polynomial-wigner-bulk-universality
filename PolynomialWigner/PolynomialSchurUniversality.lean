import PolynomialWigner.PolynomialSchurBoundaryNormalization
import PolynomialWigner.ProvedUnitaryCorrelationUniversality
import PolynomialWigner.OrthogonalHierarchyConvergence
import PolynomialWigner.UnitarySineCorrelationUniversality

/-! Theorem 4.11 for arbitrary fixed polynomial Schur linearizations:
regular-energy universality follows from the original Wigner assumptions.
No minimality, noncompositeness or probabilistic local-law input is needed. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}

 theorem polynomialSchur_vague_universality
    {β : Beta} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (process : ScaledProcess L E b.sigma) :
    VagueLawConverges μ process.configuration
      ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) := by
  have hh := W.polynomialSchur_approximateHierarchy S hp L E b hreg hreal hK0 hK
  exact vagueLawConverges_gaussian_bulk_of_hierarchy L E b.sigma b.center process hh

/-- The article's exact scale Nπρ(E), with canonical measurable polynomial
particle labels and an actual Gaussian bulk target, in both symmetry classes. -/
theorem polynomialSchur_density_normalized_vague_universality
    {β : Beta} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j) :
    VagueLawConverges μ
      (canonicalScaledProcess (canonicalSpectralRealization W p hp)
        E (Real.pi*fockSpectralDensity p hp E)).configuration
      ((gaussianBulkReference β).countingLaw : Measure LocalCountingMeasure) := by
  rw [←S.sigma_eq_fockSpectralDensity hp E b hreg]
  exact polynomialSchur_vague_universality W S hp (canonicalSpectralRealization W p hp)
    E b hreg hreal hK0 hK (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma)

/-- The arbitrary regular linearization also gives every factorial correlation
in the unitary class, with the genuine simple Gaussian target. -/
theorem polynomialSchur_unitary_universality
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k .two Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (process : ScaledProcess L E b.sigma) :
    VagueLawConverges μ process.configuration unitaryGaussianTarget.law ∧
      CorrelationConverges L E b.sigma unitaryGaussianTarget := by
  have hh := W.polynomialSchur_approximateHierarchy S hp L E b hreg
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  exact unitary_universality_of_hierarchy L E b.sigma b.center process hh

/-- Every compact continuous factorial test converges to the literal sine
kernel determinant, at every order and every regular energy of the given pencil. -/
theorem polynomialSchur_unitary_sine_correlation
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k .two Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (process : ScaledProcess L E b.sigma)
    (q : ℕ) (φ : (Fin q→ℝ)→ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Filter.Tendsto (fun N => ∫ω,factorialStatistic (scaledParticles L E b.sigma N ω) φ ∂μ)
      Filter.atTop (nhds (∫x : Fin q→ℝ,φ x*Matrix.det (fun i j => sineKernel (x i) (x j)))) := by
  have hh := W.polynomialSchur_approximateHierarchy S hp L E b hreg
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
  exact unitary_sine_correlation_of_hierarchy L E b.sigma b.center process hh q φ hφ hs

end PolynomialWigner
