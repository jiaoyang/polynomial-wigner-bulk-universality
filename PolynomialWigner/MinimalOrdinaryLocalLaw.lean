import PolynomialWigner.MinimalOptimalAveragedLaw
import PolynomialWigner.MinimalOrdinaryEstimateEvents

/-! The complete ordinary reference-event interfaces, with both sharp
entrywise and optimal averaged estimates, for the genuine minimal pencil. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_ordinary_reference_events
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
    ∃M : ℝ,0 ≤ M ∧ ∀ρ : ℝ,0 < ρ→
      Nonempty (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ) ∧
      Nonempty (OrdinaryResolventEstimateEvent W P D E averagedReferenceHeight M ρ) := by
  obtain ⟨δ,hδ,havg⟩ := W.minimal_optimal_averaged_strip_law p hp b₀ hNil hb hr ho hs B E hR
  exact W.minimal_ordinary_reference_events_of_averaged p hp b₀ hNil hb hr ho hs B E δ hδ hR havg

end WignerInput
end PolynomialWigner
