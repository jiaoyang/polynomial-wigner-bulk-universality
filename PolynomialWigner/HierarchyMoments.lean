import PolynomialWigner.Integrability

/-!
# Counting moments from the full loop hierarchy

This is the uniform-moment argument of Lemma 4.9 at the parameter `i`, which
is sufficient for every bounded counting interval.  Finite-size integrability
comes from the deterministic denominator bounds, before any moment absorption.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter

namespace PolynomialWigner

theorem uniformCountMoments_of_hierarchy {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : WignerInput k β Ω μ}
    {p : NCPolynomial k} (spectrum : SpectralRealization W p)
    (E σ center : ℝ) (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center) :
    UniformCountMoments μ process.configuration := by
  intro a b q
  simp_rw [process.measure_eq, finite_dirac_count]
  have hx := measurable_scaledParticles spectrum E σ
  refine ⟨fun N => integrable_particleCount_pow μ _ (hx N) a b q, ?_⟩
  obtain ⟨C, hC⟩ := uniform_resolvent_moments_I_of_hierarchy μ β
    (scaledParticles spectrum E σ) center hx h q
  let R := |a| + |b|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha : -R ≤ a := by dsimp [R]; linarith [neg_abs_le a, abs_nonneg b]
  have hb : b ≤ R := by dsimp [R]; linarith [le_abs_self b, abs_nonneg a]
  refine ⟨(1 + R ^ 2) ^ q * C, fun N => ?_⟩
  exact (integral_particleCount_pow_le μ _ (hx N) center a b R hR ha hb q
    (integrable_microscopicResolvent_norm_pow (hx N) center (by simp) q)).trans
      (mul_le_mul_of_nonneg_left (hC N) (by positivity))

end PolynomialWigner
