import PolynomialWigner.LoopEquations
import PolynomialWigner.FactorialConvergence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# General-order factorial tensor observables

Inclusion-exclusion is performed on particle labels. The recursion thus remains
valid for configurations with repeated particle locations.
-/

noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory

namespace PolynomialWigner

theorem vagueLawConverges_factorial_tensor {k β Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (target : TargetProcess) (hw : VagueLawConverges μ Ξ.configuration target.law)
    (hc : UniformCountMoments μ Ξ.configuration) {q : ℕ}
    (f : Fin q → ℝ →C_c ℝ) :
    Filter.Tendsto (fun N => ∫ ω,
      factorialStatistic (scaledParticles L E σ N ω) (fun y => ∏ j, f j (y j)) ∂μ)
      Filter.atTop (𝓝 (target.factorialExpectation q (fun y => ∏ j, f j (y j)))) := by
  letI : IsProbabilityMeasure target.law := target.probability
  obtain ⟨R, C, _, hC, hb, hs⟩ := tensor_test_box_bound f
  let φ : (Fin q → ℝ) → ℝ := fun y => ∏ j, f j (y j)
  have hφ : Continuous φ := continuous_finset_prod _ fun j _ => (f j).continuous.comp (continuous_apply j)
  have hsφ := tensor_test_support f (Set.Icc (-R) R) hs
  let F := tensorFactorialObservable f
  have hF : Continuous F := continuous_tensorFactorialObservable f
  have heq (N ω) : F (Ξ.configuration N ω) =
      factorialStatistic (scaledParticles L E σ N ω) φ :=
    tensorFactorialObservable_finite _ f _ (Ξ.measure_eq N ω)
  have hxm (N i) : Measurable (fun ω => scaledParticles L E σ N ω i) :=
    measurable_const.mul ((L.measurable_eigenvalue N i).sub_const E)
  have hfi (N) : Integrable (fun ω => F (Ξ.configuration N ω)) μ := by
    simp_rw [heq]
    exact integrable_factorialStatistic μ _ (hxm N) φ hφ.measurable (-R) R C hC hb hsφ
  have hfs (N) : Integrable (fun ω => F (Ξ.configuration N ω) ^ 2) μ := by
    simp_rw [heq]
    exact (integral_factorialStatistic_sq_le μ _ (hxm N) φ hφ.measurable
      (-R) R C hC hb hsφ).1
  obtain ⟨M, hM⟩ := (hc (-R) R (q * 2)).2
  have hsource (N) : (∫ ω, F (Ξ.configuration N ω) ^ 2 ∂μ) ≤ C ^ 2 * M := by
    simp_rw [heq]
    apply (integral_factorialStatistic_sq_le μ _ (hxm N) φ hφ.measurable
      (-R) R C hC hb hsφ).2.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
    convert hM N using 1
    congr 1
    funext ω
    rw [Ξ.measure_eq, finite_dirac_count]
  have haebound : ∀ᵐ ξ ∂target.law,
      |F ξ| ≤ C * (ξ.measure (Set.Icc (-R) R)).toReal ^ q := by
    filter_upwards [target.simple] with ξ hξ
    change |tensorFactorialObservable f ξ| ≤ _
    rw [tensorFactorialObservable_eq_factorial_integral f ξ hξ]
    exact ξ.abs_factorial_integral_le_count_pow hξ φ (-R) R C hC hb hsφ
  have hνi : Integrable F target.law := by
    apply ((target.count_moments_integrable (-R) R q).const_mul C).mono'
      hF.measurable.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using haebound
  have hνs : Integrable (fun ξ => F ξ ^ 2) target.law := by
    apply ((target.count_moments_integrable (-R) R (q * 2)).const_mul (C ^ 2)).mono'
      (hF.measurable.pow_const 2).aestronglyMeasurable
    filter_upwards [haebound] with ξ hξ
    have h := pow_le_pow_left₀ (abs_nonneg _) hξ 2
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs, mul_pow, ← pow_mul] using h
  have h := vagueLawConverges_integral_of_second_moments μ Ξ.configuration
    Ξ.measurable_configuration target.law hw F hF hfi hfs (C ^ 2 * M) hsource hνi hνs
  simpa only [heq, target_factorialExpectation_tensor] using h

end PolynomialWigner
