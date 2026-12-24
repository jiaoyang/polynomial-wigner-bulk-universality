import PolynomialWigner.MinimalPhysicalFock
import PolynomialWigner.OperatorSpectralMeasure

/-! The article's deterministic polynomial law is an actual compact spectral
probability measure of the concrete full-Fock polynomial. Its Stieltjes
transform is the distinguished entry of the constructed minimal Dyson branch. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators ComplexOrder
open MeasureTheory
namespace PolynomialWigner
variable {k : ℕ} (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)

/-- The actual deterministic law of a polynomial in the free semicircular
Fock family, defined independently of a choice of linearization. -/
def fockSpectralLaw : ProbabilityMeasure ℝ :=
  operatorSpectralLaw (PolynomialDescriptor.fockPolynomial p)
    (PolynomialDescriptor.fockPolynomial_selfAdjoint hp) (Fock.vacuum k) Fock.norm_vacuum

theorem fockSpectralLaw_compact_support :
    (fockSpectralLaw p hp : Measure ℝ)
      (Set.Icc (-‖PolynomialDescriptor.fockPolynomial p‖) ‖PolynomialDescriptor.fockPolynomial p‖)ᶜ = 0 :=
  operatorSpectralLaw_compl_Icc _ _ _ _

theorem fockSpectralLaw_stieltjes (z : ℂ) (hz : z.im ≠ 0) :
    Fock.expectation (Ring.inverse (evalStarAlgebra p Fock.semicircular - z • 1)) =
      ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ) := by
  rw [Fock.expectation_eq_inner]
  exact operatorSpectralLaw_resolvent _ _ _ _ z hz

theorem fockSpectralLaw_moment (n : ℕ) :
    (∫ x, (x : ℂ) ^ n ∂(fockSpectralLaw p hp : Measure ℝ)) =
      Fock.expectation ((evalStarAlgebra p Fock.semicircular) ^ n) := by
  rw [Fock.expectation_eq_inner]
  exact operatorSpectralLaw_moment _ _ _ _ n

/-- Lemma 2.2 for the actual canonical minimal pencil: the physical matrix
branch, probability law and scalar Stieltjes formula are all constructed. -/
theorem exists_minimal_physical_dyson_with_law (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧ d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      UpperHolomorphic D ∧
      (∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) ∧
      (∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
        ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
      ∃ Mlimit : InternalMatrix d, Mlimit.conjTranspose = Mlimit ∧
        Filter.Tendsto D.M (Filter.cocompact ℂ) (𝓝 Mlimit) := by
  obtain ⟨d, L, D, hL, hd, hHol, hPos, hEntry, hLim⟩ :=
    exists_minimal_physical_dyson p hp hnc
  refine ⟨d, L, D, hL, hd, hHol, hPos, ?_, hLim⟩
  intro z hz
  rw [hEntry, fockSpectralLaw_stieltjes p hp z hz]

end PolynomialWigner
