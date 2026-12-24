import PolynomialWigner.AnchoredFullConvergence
import PolynomialWigner.FactorialTopology

/-! Full point-process and factorial-correlation convergence from the actual
β = 2 approximate hierarchy and an identified exact-hierarchy reference law. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

/-- Once a reference point process is represented by an exact anchored
hierarchy law, the approximate hierarchy proves vague convergence and every
compactly supported factorial-correlation limit. -/
theorem convergence_to_exactHierarchy_target_two
    {k Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k .two Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ .two (scaledParticles spectrum E σ) center)
    (ν : ProbabilityMeasure AnchoredCountingState)
    (hh : ExactAnchoredHierarchy (ν : Measure AnchoredCountingState) .two)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (target : TargetProcess)
    (hlaw : target.law = (anchoredCountingLaw ν : Measure LocalCountingMeasure)) :
    VagueLawConverges μ process.configuration target.law ∧
      CorrelationConverges spectrum E σ target := by
  have hw := vagueLawConverges_of_exactHierarchy_two spectrum E σ center process h ν hh ha he
  rw [← hlaw] at hw
  exact ⟨hw,vagueLawConverges_correlationConverges spectrum E σ process target hw
    (uniformCountMoments_of_hierarchy spectrum E σ center process h)⟩

end PolynomialWigner
