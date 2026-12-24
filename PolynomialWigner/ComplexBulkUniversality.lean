import PolynomialWigner.ProvedBulkUniversality
import PolynomialWigner.ComplexFactorialConvergence

/-! The article's factorial correlation conclusions also hold for complex-valued
compact continuous tests, with genuine complex label sums and expectations. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
universe u
variable {k : ℕ}

theorem noncomposite_complex_bulk_universality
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
          E (Real.pi*fockSpectralDensity p hp E) (gaussianTarget β) := by
  obtain ⟨T,hT,h⟩ := noncomposite_bulk_universality.{u} p hp hnc hncmp
  refine ⟨T,hT,?_⟩
  intro β hr E hE hρ Ω _ μ _ W
  obtain ⟨hv,hc⟩ := h β hr E hE hρ Ω μ W
  exact ⟨hv,hc.complex⟩

theorem polynomialSchur_complex_bulk_universality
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
      ComplexCorrelationConverges L E b.sigma (gaussianTarget β) := by
  obtain ⟨hv,hc⟩ := polynomialSchur_bulk_universality W S hp L E b hreg hreal hK0 hK process
  exact ⟨hv,hc.complex⟩

end PolynomialWigner
