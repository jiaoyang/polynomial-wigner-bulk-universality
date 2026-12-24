import PolynomialWigner.LoopEquations
import PolynomialWigner.Model

/-!
# Finite-particle integrability

Off-real reciprocal denominators are bounded independently of the particle positions.
Consequently every finite-N resolvent moment and every mixed loop integrand is
integrable for a finite measure, as soon as the particle coordinates are measurable.
These are proved consequences of the finite-particle model, not probabilistic inputs.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace PolynomialWigner

theorem measurable_scaledParticles {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ : ℝ) (N : ℕ) (i : Fin N) :
    Measurable (fun ω => scaledParticles spectrum E σ N ω i) :=
  ((spectrum.measurable_eigenvalue N i).sub_const E).const_mul ((N : ℝ) * σ)

theorem scaledParticles_resolventMoments {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ) :
    ResolventMoments μ (scaledParticles spectrum E σ) center :=
  resolventMoments_of_measurable (measurable_scaledParticles spectrum E σ) center

theorem scaledParticles_hierarchyIntegrable {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (spectrum : SpectralRealization W p) (E σ center : ℝ) :
    HierarchyIntegrable μ β (scaledParticles spectrum E σ) center :=
  hierarchyIntegrable_of_measurable (measurable_scaledParticles spectrum E σ) β center

end PolynomialWigner
