import PolynomialWigner.FactorialConvergence

/-! The canonical measurable counting configuration of a finite real spectrum. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

def canonicalScaledProcess {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) : ScaledProcess L E σ where
  configuration N ω := finiteCountingConfiguration (scaledParticles L E σ N ω)
  measurable_configuration N := (measurable_finiteCountingConfiguration N).comp
    (measurable_pi_iff.mpr (fun i=>((L.measurable_eigenvalue N i).sub_const E).const_mul ((N:ℝ)*σ)))
  measure_eq _ _ := rfl

end PolynomialWigner
