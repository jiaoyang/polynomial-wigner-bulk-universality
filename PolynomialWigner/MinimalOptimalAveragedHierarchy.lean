import PolynomialWigner.MinimalAveragedHierarchy
import PolynomialWigner.MinimalOrdinaryEstimateEvents

/-! The microscopic approximate hierarchy from the original Wigner input
and the optimal averaged strip law. All entrywise, counting, reciprocal,
regular trace, and microscopic decomposition estimates are proved internally. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hnil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
local notation "P" => polynomialMinimalPencil p hp b₀ hb hr hs B
local notation "D" => FockSchurRealization.dysonData (minimalFockSchurRealization p hp b₀ hnil hb hr ho hs B)

include hnil ho in
theorem minimal_approximateHierarchy_of_optimal_averaged_law
    (A : MinimalDeterministicData p hp P D)
    (L : SpectralRealization W p) (E : ℝ) (b : BoundaryData (Fintype.card κ))
    (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hB : β=.one → ∀i,∃w,B i=descriptorProjectedWord
      (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w)
    (δ : ℝ) (hδ : 0 < δ) (havg : OptimalAveragedStripLaw W P D E δ) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  obtain ⟨M,hM,hO⟩ := W.minimal_ordinary_reference_events_of_averaged
    p hp b₀ hnil hb hr ho hs B E δ hδ hreg.1 havg
  have hlocal := averaged_reference_of_ordinary_events W P D E M
    (fun ρ hρ => (hO ρ hρ).2)
  have hSchur := polynomialMinimalPencil_polynomialSchurControl p hp b₀ hnil hb hr ho hs B
  have htrace := A.signed_regular_traces_of_ordinary_events W E b hreg M hM hSchur
    (fun ρ hρ => (hO ρ hρ).1)
  exact W.minimal_approximateHierarchy_of_averaged_and_traces
    p hp b₀ hnil hb hr ho hs B A L E b hreg hreal hB hlocal htrace

end WignerInput
end PolynomialWigner
