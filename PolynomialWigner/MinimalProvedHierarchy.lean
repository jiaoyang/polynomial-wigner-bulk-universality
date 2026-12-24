import PolynomialWigner.MinimalOptimalAveragedHierarchy
import PolynomialWigner.MinimalOrdinaryLocalLaw

/-! The microscopic approximate hierarchy is proved from the original Wigner
assumptions and actual regularity of the canonical minimal Fock solution.
No local-law, moment, counting, source, or microscopic-control premise remains. -/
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
theorem minimal_approximateHierarchy
    (hnc : Nonconstant p) (L : SpectralRealization W p)
    (E : ℝ) (b : BoundaryData (Fintype.card κ)) (hreg : RegularAt D E b)
    (hreal : β=.one → RealCoefficients p)
    (hB : β=.one → ∀i,∃w,B i=descriptorProjectedWord
      (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb w) :
    ApproximateHierarchy μ β (scaledParticles L E b.sigma) b.center := by
  obtain ⟨A⟩ := minimalFockSchurRealization_deterministicData p hp hnc b₀ hnil hb hr ho hs B
  obtain ⟨δ,hδ,havg⟩ := W.minimal_optimal_averaged_strip_law
    p hp b₀ hnil hb hr ho hs B E hreg.1
  exact W.minimal_approximateHierarchy_of_optimal_averaged_law
    p hp b₀ hnil hb hr ho hs B A L E b hreg hreal hB δ hδ havg

end WignerInput
end PolynomialWigner
