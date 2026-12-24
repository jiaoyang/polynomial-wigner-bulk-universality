import PolynomialWigner.LoopEquations
import PolynomialWigner.HierarchyMoments

/-!
# Joint vague and resolvent-anchor subsequences

Uniform compact counting moments and a uniform second moment of a complex anchor
produce a jointly weakly convergent subsequence. For the article, the anchor is
the centered microscopic resolvent at `i`; its second moment is proved from the
loop hierarchy in `HierarchyMoments.lean`.
-/
noncomputable section
open scoped Topology ENNReal BoundedContinuousFunction
open MeasureTheory Filter Set

namespace PolynomialWigner

theorem exists_joint_subsequence_of_hierarchy
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ)
    (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center) :
    ∃ (ν : ProbabilityMeasure JointCountingState) (r : ℕ → ℕ), StrictMono r ∧
      ∀ F : JointCountingState →ᵇ ℝ,
        Tendsto (fun N => ∫ ω, F (process.configuration (r N) ω,
          microscopicResolvent (scaledParticles spectrum E σ (r N) ω) center Complex.I) ∂μ)
          atTop (𝓝 (∫ c, F c ∂(ν : Measure JointCountingState))) := by
  have hx := measurable_scaledParticles spectrum E σ
  obtain ⟨C, hC⟩ := uniform_resolvent_moments_I_of_hierarchy μ β
    (scaledParticles spectrum E σ) center hx h 2
  exact exists_joint_subsequence_of_moments process.configuration
    (fun N ω => microscopicResolvent (scaledParticles spectrum E σ N ω) center Complex.I)
    process.measurable_configuration
    (fun N => measurable_microscopicResolvent (hx N) center (by simp))
    (uniformCountMoments_of_hierarchy spectrum E σ center process h)
    (fun N => integrable_microscopicResolvent_norm_pow (hx N) center (by simp) 2) C hC

end PolynomialWigner
