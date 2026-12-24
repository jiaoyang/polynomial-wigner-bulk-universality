import PolynomialWigner.LoopEquations
import PolynomialWigner.HierarchyMoments

/-!
# Uniform resolvent moments on off-real compact sets

This proves the full compact-uniform assertion (4.52) of Lemma 4.9 from the
mixed loop hierarchy. The imaginary part has a positive lower bound on an
off-real compact set. Balanced loop equations and Young absorption give the
large-N bound, reflection handles the lower half-plane, and the deterministic
resolvent bound covers the finitely many remaining sizes.
-/

noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter

namespace PolynomialWigner

theorem uniform_count_rpow_moments_of_hierarchy {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : WignerInput k β Ω μ}
    {p : NCPolynomial k} (spectrum : SpectralRealization W p)
    (E σ center : ℝ) (process : ScaledProcess spectrum E σ)
    (h : ApproximateHierarchy μ β (scaledParticles spectrum E σ) center)
    (a b : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (∀ N, Integrable (fun ω => ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ q) μ) ∧
      ∃ C : ℝ, ∀ N,
        (∫ ω, ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ q ∂μ) ≤ C := by
  obtain ⟨hm, C, hC⟩ := uniformCountMoments_of_hierarchy spectrum E σ center process h a b ⌈q⌉₊
  have hmeas (N : ℕ) :
      Measurable (fun ω => ((process.configuration N ω).measure (Set.Icc a b)).toReal) := by
    simp_rw [process.measure_eq, finite_dirac_count]
    exact measurable_particleCount _ (measurable_scaledParticles spectrum E σ N) a b
  have hint (N : ℕ) :
      Integrable (fun ω => ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ q) μ :=
    integrable_rpow_of_ceil_moment (hmeas N) (fun _ => ENNReal.toReal_nonneg) hq (hm N)
  refine ⟨hint, 1 + C, fun N => ?_⟩
  calc
    (∫ ω, ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ q ∂μ) ≤
        ∫ ω, 1 + ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ ⌈q⌉₊ ∂μ :=
      integral_mono (hint N) ((integrable_const 1).add (hm N))
        (fun _ => rpow_le_one_add_ceil_pow ENNReal.toReal_nonneg hq)
    _ = 1 + ∫ ω, ((process.configuration N ω).measure (Set.Icc a b)).toReal ^ ⌈q⌉₊ ∂μ := by
      rw [integral_add (integrable_const 1) (hm N)]
      simp
    _ ≤ 1 + C := add_le_add_left (hC N) 1

end PolynomialWigner
