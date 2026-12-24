import PolynomialWigner.MinimalPhysicalNilpotency
import PolynomialWigner.FockSpectralLaw
import PolynomialWigner.FiniteRegularity

/-! Proposition 2.5 for the actual canonical minimal physical branch.
Every former physical input has now been constructed: free operators, scalar
resolvent, matrix Dyson equation, holomorphy, auxiliary limit and nilpotency. -/
noncomputable section
open scoped Topology BigOperators ComplexOrder
open Filter MeasureTheory
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem minimalFockSchurRealization_conditionR_outside_finite_set
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
    ∃ exceptional : Set ℝ, exceptional.Finite ∧
      ∀ E ∉ exceptional, ConditionR S.dysonData E := by
  intro S
  exact conditionR_outside_finite_set_of_nilpotent_limit S.dysonData S.upperHolomorphic
    S.limit (S.tendsto_M.mono_left inf_le_left) S.limit_hermitian (freeDegree p + 1)
      (minimalFockSchurRealization_limit_jointlyNilpotent p hp b₀ hN hb hr ho hs B)

/-- A nonconstant selfadjoint polynomial has an actual minimal physical Dyson
branch that is regular outside a finite set of real energies.  In particular,
holomorphy, the physical auxiliary limit, algebraicity and regularity are no
longer additional hypotheses. -/
theorem exists_minimal_physical_regular_linearization
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, ∃ D : DysonData L,
      L.Realizes p ∧ d + 1 = Module.finrank ℂ (PolynomialMinimalState p) ∧
      UpperHolomorphic D ∧
      (∀ z : ℂ, 0 < z.im → (hermitianImag (D.M z)).PosSemidef) ∧
      (∀ z : ℂ, z.im ≠ 0 → D.M z 0 0 =
        ∫ x, ((x : ℂ) - z)⁻¹ ∂(fockSpectralLaw p hp : Measure ℝ)) ∧
      ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional, ConditionR D E := by
  classical
  obtain ⟨b₀, hN, hb, hr, ho, hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
  refine ⟨_, polynomialMinimalPencil p hp b₀ hb hr hs B, S.dysonData,
    polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B, ?_, S.upperHolomorphic,
    S.imaginary_posSemidef, ?_,
    minimalFockSchurRealization_conditionR_outside_finite_set p hp b₀ hN hb hr ho hs B⟩
  · have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
    simpa [Fintype.card_sum, Nat.add_comm] using he.symm
  · intro z hz
    change S.M z 0 0 = _
    rw [S.physical_entry]
    exact fockSpectralLaw_stieltjes p hp z hz

end PolynomialWigner
