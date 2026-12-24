import PolynomialWigner.SharpMinorGoodEvents
import PolynomialWigner.MinimalSharpOrdinaryLaw

/-! The sharp ordinary law for every fixed number of deleted physical rows for the same canonical minimal pencil and
its actual Fock Dyson solution, from original Wigner assumptions. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- No local-law, concentration, moment-matching, or high-height branch
hypothesis remains: these are all derived from the original Wigner input. -/
theorem minimal_finiteMinorOrdinaryLaw
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E : ℝ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
    ∃δ Q : ℝ,0 < δ ∧ 0 < Q ∧ FiniteMinorOrdinaryLaw W P D E δ Q := by
  intro P D
  obtain ⟨δ,hδ,hsharp⟩ := W.minimal_sharp_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  exact hsharp.exists_finiteMinorOrdinaryLaw
    (polynomialMinimalPencil_realizes p hp b₀ hNil hb hr ho hs B) hδ hR
    (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).upperHolomorphic

end WignerInput
end PolynomialWigner
