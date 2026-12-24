import PolynomialWigner.FockSchurBounds
import PolynomialWigner.OperatorMinimalPencil

/-! The canonical minimal selfadjoint polynomial pencil has an actual physical
Dyson branch, constructed on full Fock space. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Concrete Fock Schur data for the same minimal pencil used by the algebraic
minimality theorem. Every structure field is supplied by a proved polynomial
identity or by the actual Hilbert-space construction. -/
def minimalFockSchurRealization (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    FockSchurRealization (ι := κ) (polynomialMinimalPencil p hp b₀ hb hr hs B) where
  polynomial := evalStarAlgebra p Fock.semicircular
  polynomial_selfAdjoint := hp.evalStarAlgebra Fock.semicircular Fock.semicircular_selfAdjoint
  diagonal := (minimalOperatorPencil p b₀ hb hr B Fock.semicircular 0).toBlocks₁₁ () ()
  auxiliary := minimalOperatorAuxiliary p b₀ hb hr B Fock.semicircular
  auxiliaryInverse := minimalOperatorAuxiliaryInverse p b₀ hb hr B Fock.semicircular
  column := (minimalOperatorPencil p b₀ hb hr B Fock.semicircular 0).toBlocks₂₁
  auxiliary_hermitian := minimalOperatorAuxiliary_hermitian p hp b₀ hb hr hs B
    Fock.semicircular Fock.semicircular_selfAdjoint
  auxiliary_mul_inverse := (minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B
    Fock.semicircular).1
  inverse_mul_auxiliary := (minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B
    Fock.semicircular).2
  schur := congrArg (fun M : Matrix Unit Unit (Fock.Operator k) => M () ())
    (minimalOperatorPencil_schur p hp b₀ hN hb hr ho hs B
      Fock.semicircular Fock.semicircular_selfAdjoint)
  pencil_eq z := by
    have he := polynomialMinimalPencil_operator_evaluation p hp b₀ hb hr hs B
      Fock.semicircular z
    change Fock.operatorPencil _ _ = _
    change Fock.operatorPencil _ _ = _ at he
    rw [he, minimalOperatorPencil_blocks p hp b₀ hb hr hs B
      Fock.semicircular Fock.semicircular_selfAdjoint z]

/-- Existence of the actual physical Dyson branch for a minimal selfadjoint
linearization of every nonconstant selfadjoint free polynomial.  Its positivity,
holomorphy, scalar resolvent entry, and auxiliary limit are all conclusions. -/
theorem exists_minimal_physical_dyson (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧ d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      UpperHolomorphic D ∧
      (∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) ∧
      (∀ z : ℂ, D.M z 0 0 = Fock.expectation
        (Ring.inverse (evalStarAlgebra p Fock.semicircular - z • 1))) ∧
      ∃ Mlimit : InternalMatrix d, Mlimit.conjTranspose = Mlimit ∧
        Tendsto D.M (cocompact ℂ) (𝓝 Mlimit) := by
  classical
  obtain ⟨b₀, hN, hb, hr, ho, hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
  refine ⟨_, polynomialMinimalPencil p hp b₀ hb hr hs B, S.dysonData,
    polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B, ?_, S.upperHolomorphic,
    S.imaginary_posSemidef, S.physical_entry, S.limit, S.limit_hermitian, S.tendsto_M⟩
  have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
  simpa [Fintype.card_sum, Nat.add_comm] using he.symm

end PolynomialWigner
