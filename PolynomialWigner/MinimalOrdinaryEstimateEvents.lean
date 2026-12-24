import PolynomialWigner.OrdinaryReferenceEvents
import PolynomialWigner.MinimalSharpOrdinaryLaw

/-! For the actual canonical minimal realization, the optimal averaged strip
law is the sole remaining input to both ordinary reference event interfaces. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimal_ordinary_reference_events_of_averaged
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E δ : ℝ) (hδ : 0 < δ)
    (hR : ConditionR (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E)
    (havg : OptimalAveragedStripLaw W (polynomialMinimalPencil p hp b₀ hb hr hs B)
      (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData E δ) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    let D := (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).dysonData
    ∃M : ℝ,0 ≤ M ∧ ∀ρ : ℝ,0 < ρ→
      Nonempty (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ) ∧
      Nonempty (OrdinaryResolventEstimateEvent W P D E averagedReferenceHeight M ρ) := by
  intro P D
  obtain ⟨δs,hδs,hsharp⟩ := W.minimal_sharp_ordinary_entrywise_law p hp b₀ hNil hb hr ho hs B E hR
  exact ordinary_reference_events_of_sharp_and_averaged W P D E hR
    (minimalFockSchurRealization p hp b₀ hNil hb hr ho hs B).upperHolomorphic
    δs δ hδs hδ hsharp havg

end WignerInput
end PolynomialWigner
