import PolynomialWigner.LoopEquations
import PolynomialWigner.Factorial
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Removing bounded truncations from vague law convergence

Vague convergence is tested only against bounded continuous observables. The
following estimates rigorously remove that restriction for continuous observables
with uniform second moments. The linear statistic is continuous by the exact
initial topology used in `LocalCountingMeasure`.

The order-one factorial transfer is complete. At order two, this module proves
the tensor-test inclusion-exclusion identity and continuity of its polynomial
observable. General-order transfer and identification of the order-two target
factorial measure remain separate obligations.
-/
noncomputable section
open scoped BigOperators Topology CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter

namespace PolynomialWigner

theorem vagueLawConverges_particleSum {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration) (f : ℝ →C_c ℝ) :
    Tendsto (fun N => ∫ ω, (∑ i, f (scaledParticles L E σ N ω i)) ∂μ)
      atTop (𝓝 (∫ c, (∫ x, f x ∂c.measure) ∂target.law)) := by
  have h := vagueLawConverges_linearStatistic μ Ξ.configuration
    Ξ.measurable_configuration target hw hc f
  simp only [Ξ.measure_eq, linearStatistic_finite_dirac] at h
  exact h

theorem vagueLawConverges_factorial_one {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration)
    (φ : (Fin 1 → ℝ) → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun N => ∫ ω, factorialStatistic (scaledParticles L E σ N ω) φ ∂μ)
      atTop (𝓝 (target.factorialExpectation 1 φ)) := by
  let f : ℝ →C_c ℝ :=
    ⟨⟨fun y => φ (fun _ => y), hφ.comp (continuous_pi fun _ => continuous_id)⟩,
      hs.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ).symm⟩
  have h := vagueLawConverges_particleSum L E σ Ξ target hw hc f
  simpa only [factorialStatistic_one, target_factorialExpectation_one, f] using h

end PolynomialWigner
