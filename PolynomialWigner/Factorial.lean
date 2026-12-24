import PolynomialWigner.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Factorial statistics and counting moments

The factorial statistic sums over injective particle-label maps, not distinct
particle locations. The estimates therefore remain valid when eigenvalues repeat.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
open MeasureTheory

namespace PolynomialWigner

theorem uniformIntegrable_factorialStatistic_of_uniformCountMoments
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (hc : UniformCountMoments μ Ξ.configuration) {q : ℕ}
    (φ : (Fin q → ℝ) → ℝ) (hφ : Measurable φ)
    (a b C : ℝ) (hC : 0 ≤ C) (hbound : ∀ y, |φ y| ≤ C)
    (hsupport : ∀ y, (¬ ∀ j, y j ∈ Set.Icc a b) → φ y = 0) :
    UniformIntegrable (fun N ω => factorialStatistic (scaledParticles L E σ N ω) φ) 1 μ := by
  obtain ⟨M, hM⟩ := (hc a b (q * 2)).2
  apply uniformIntegrable_factorialStatistic_of_count_moment μ _
    (fun N i => measurable_const.mul
      ((L.measurable_eigenvalue N i).sub_const E))
    φ hφ a b C hC hbound hsupport M
  intro N
  convert hM N using 1
  congr 1
  funext ω
  rw [Ξ.measure_eq, finite_dirac_count]
  rfl

theorem uniformIntegrable_factorialStatistic_compact
    {k β Ω} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : WignerInput k β Ω μ} {p : NCPolynomial k}
    (L : SpectralRealization W p) (E σ : ℝ) (Ξ : ScaledProcess L E σ)
    (hc : UniformCountMoments μ Ξ.configuration) {q : ℕ}
    (φ : (Fin q → ℝ) → ℝ) (hφ : Continuous φ) (hsupport : HasCompactSupport φ) :
    UniformIntegrable (fun N ω => factorialStatistic (scaledParticles L E σ N ω) φ) 1 μ := by
  obtain ⟨R, C, _, hC, hbound, hs⟩ := compact_test_box_bound φ hφ hsupport
  exact uniformIntegrable_factorialStatistic_of_uniformCountMoments
    L E σ Ξ hc φ hφ.measurable (-R) R C hC hbound hs

end PolynomialWigner
