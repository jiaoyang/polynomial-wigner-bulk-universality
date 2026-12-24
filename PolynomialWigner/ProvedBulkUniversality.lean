import PolynomialWigner.ProvedOrthogonalCorrelationUniversality
import PolynomialWigner.ProvedUnitaryCorrelationUniversality
import PolynomialWigner.PolynomialSchurUniversality

/-! Complete article-facing universality statements, including factorial
correlations, in both Wigner symmetry classes. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem gaussian_universality_of_hierarchy
    {β : Beta} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ center : ℝ) (process : ScaledProcess L E σ)
    (h : ApproximateHierarchy μ β (scaledParticles L E σ) center) :
    VagueLawConverges μ process.configuration (gaussianTarget β).law ∧
      CorrelationConverges L E σ (gaussianTarget β) := by
  have hv : VagueLawConverges μ process.configuration (gaussianTarget β).law := by
    rw [gaussianTarget_law]
    exact vagueLawConverges_gaussian_bulk_of_hierarchy L E σ center process h
  exact ⟨hv,vagueLawConverges_correlationConverges L E σ process (gaussianTarget β) hv
    (uniformCountMoments_of_hierarchy L E σ center process h)⟩

/-- Theorem 4.11, for every fixed regular polynomial Schur realization.
All probabilistic estimates and Gaussian identification are proved. -/
theorem polynomialSchur_bulk_universality
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    {β : Beta} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (S : P.PolynomialSchurRealization p)
    (hp : SelfAdjointPolynomial p) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt (S.fockSchurRealization hp).dysonData E b)
    (hreal : β=.one → RealCoefficients p)
    (hK0 : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (process : ScaledProcess L E b.sigma) :
    VagueLawConverges μ process.configuration (gaussianTarget β).law ∧
      CorrelationConverges L E b.sigma (gaussianTarget β) := by
  exact gaussian_universality_of_hierarchy L E b.sigma b.center process
    (W.polynomialSchur_approximateHierarchy S hp L E b hreg hreal hK0 hK)

/-- Theorem 4.11 with the article's density normalization, for the canonical
measurable eigenvalues of the original polynomial Wigner matrix. -/
theorem polynomialSchur_density_normalized_bulk_universality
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
        E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) := by
  rw [←S.sigma_eq_fockSpectralDensity hp E b hreg]
  exact polynomialSchur_bulk_universality W S hp (canonicalSpectralRealization W p hp)
    E b hreg hreal hK0 hK (canonicalScaledProcess (canonicalSpectralRealization W p hp) E b.sigma)

theorem noncomposite_symmetry_bulk_universality
    (β : Beta) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hreal : β=.one → RealCoefficients p) (hnc : Nonconstant p) (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,0 < fockSpectralDensity p hp E →
      ∀(Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (W : WignerInput k β Ω μ),
        VagueLawConverges μ
          (canonicalScaledProcess (canonicalSpectralRealization W p hp)
            E (Real.pi*fockSpectralDensity p hp E)).configuration (gaussianTarget β).law ∧
        CorrelationConverges (canonicalSpectralRealization W p hp)
          E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) := by
  cases β with
  | one => exact noncomposite_orthogonal_universality p hp (hreal rfl) hnc hncmp
  | two => exact noncomposite_unitary_universality p hp hnc hncmp

/-- Theorem 1.3. One finite exceptional set works for both allowed symmetry
classes and every entry distribution satisfying the original Wigner conditions.
The set is chosen before β, the probability space, and all entry moments. -/
theorem noncomposite_bulk_universality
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
          E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) := by
  classical
  obtain ⟨T₂,hT₂,h₂⟩ := noncomposite_unitary_universality.{u} p hp hnc hncmp
  by_cases hr : RealCoefficients p
  · obtain ⟨T₁,hT₁,h₁⟩ := noncomposite_orthogonal_universality.{u} p hp hr hnc hncmp
    refine ⟨T₁∪T₂,hT₁.union hT₂,?_⟩
    intro β hreal E hE hρ Ω _ μ _ W
    cases β with
    | one => exact h₁ E (fun h=>hE (Or.inl h)) hρ Ω μ W
    | two => exact h₂ E (fun h=>hE (Or.inr h)) hρ Ω μ W
  · refine ⟨T₂,hT₂,?_⟩
    intro β hreal E hE hρ Ω _ μ _ W
    cases β with
    | one => exact (hr (hreal rfl)).elim
    | two => exact h₂ E hE hρ Ω μ W

end PolynomialWigner
