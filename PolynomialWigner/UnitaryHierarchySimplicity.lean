import PolynomialWigner.PoissonSquareRecovery
import PolynomialWigner.NonnegativeFatouExpectation
import PolynomialWigner.CompactHierarchyIntensity
import PolynomialWigner.SimplicityFromDiagonalMoments
import PolynomialWigner.HierarchyNoLinearPart

/-! The actual unitary hierarchy forces a simple counting process. Fatou's
lemma bounds the recovered squared multiplicities, and integer multiplicity
then forces equality with the proved first intensity. -/
noncomputable section
open scoped CompactlySupported Topology
open MeasureTheory Filter
namespace PolynomialWigner

theorem expected_compact_diagonal_statistic
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν)
    (f : ℝ →C_c ℝ) (hf : ∀x,0 ≤ f x) :
    Integrable (fun s : AnchoredCountingState =>
      ∫x,f x * (s.val.1.measure {x}).toReal ∂s.val.1.measure) ν ∧
      (∫s,∫x,f x * (s.val.1.measure {x}).toReal ∂s.val.1.measure ∂ν) =
        ∫s,∫x,f x ∂s.val.1.measure ∂ν := by
  let D : AnchoredCountingState → ℝ := fun s =>
    ∫x,f x * (s.val.1.measure {x}).toReal ∂s.val.1.measure
  have hbound := poisson_square_recovery_expectation_bound ν hh ha he f hf
    (fun s => (Real.pi/2) * D s)
    ((anchoredLinearCoefficient_eq_zero_ae ν hh ha he).mono
      (fun s hs => tendsto_integrated_poisson_square_recovery s hs f))
  have hD : Integrable D ν := by
    have hi := hbound.1.const_mul (2/Real.pi)
    convert hi using 1
    ext s
    field_simp
    <;> ring
  obtain ⟨hfirst,hmean⟩ := expected_compact_counting_statistic ν hh ha he f
  refine ⟨hD,le_antisymm ?_ ?_⟩
  · rw [integral_const_mul] at hbound
    rw [hmean]
    have hpi := Real.pi_pos
    have heq : Real.pi * (Real.pi⁻¹ * ∫x,f x) = ∫x,f x := by
      field_simp
    nlinarith [hbound.2]
  · apply integral_mono hfirst hD
    intro s
    exact sub_nonneg.mp (multiplicityExcess_nonneg s.val.1 f hf)

/-- Every probability law satisfying the genuine β=2 hierarchy and the
derived anchor integrability is concentrated on simple configurations. -/
theorem ae_simple_of_exactHierarchy_two
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a * ‖s.val.2‖ ^ 2)) ν) :
    ∀ᵐs∂ν,∀x : ℝ,s.val.1.measure {x} ≤ 1 := by
  exact ae_simple_of_compact_diagonal_moments ν
    (fun f => (expected_compact_counting_statistic ν hh ha he f).1)
    (fun f hf => (expected_compact_diagonal_statistic ν hh ha he f hf).1)
    (fun f hf => (expected_compact_diagonal_statistic ν hh ha he f hf).2)

end PolynomialWigner
