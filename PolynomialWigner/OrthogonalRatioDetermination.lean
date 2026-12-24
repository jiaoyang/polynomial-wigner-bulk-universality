import PolynomialWigner.LoopEquations

/-! The genuine orthogonal square-root observables determine the full anchored
law. This is a proved reduction to ordinary characteristic-ratio determination,
not an assumption of a named reference process or of CMS uniqueness. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

@[simp] theorem orthogonalCharacteristicRatios_diagonal {q : ℕ} (s : AnchoredCountingState)
    (u v : Fin q → ℂ) :
    orthogonalCharacteristicRatios s u v v = entireCharacteristicRatios s u v := by
  simp only [orthogonalCharacteristicRatios,orthogonalCharacteristicRatio_diagonal,
    entireCharacteristicRatios]

theorem orthogonalCharacteristicRatios_diagonal_eq_anchored {q : ℕ} (s : AnchoredCountingState)
    (u v : Fin q → ℂ) (huv : ∀ j, SameOpenHalfPlane (u j) (v j)) :
    orthogonalCharacteristicRatios s u v v = anchoredCharacteristicRatios s u v := by
  rw [orthogonalCharacteristicRatios_diagonal,entireCharacteristicRatios_eq_anchored s u v huv]

/-- Equality of the orthogonal observables on their original same-half-plane
branch domain implies equality of the entire random anchored state. -/
theorem anchored_law_eq_of_orthogonal_ratio_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) (μ : Measure AnchoredCountingState))
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) (ν : Measure AnchoredCountingState))
    (h : ∀ (q : ℕ) (u v w : Fin q → ℂ), (∀ j, SameOpenHalfPlane (u j) (v j)) →
      (∀ j, SameOpenHalfPlane (w j) (v j)) →
      expectedOrthogonalCharacteristicRatios (μ : Measure AnchoredCountingState) u v w =
        expectedOrthogonalCharacteristicRatios (ν : Measure AnchoredCountingState) u v w) : μ = ν := by
  apply anchored_law_eq_of_characteristic_ratio_expectations μ ν ha hb hμ hν
  intro q u v huv
  have heq := h q u v v huv (fun j => sameOpenHalfPlane_self_of_offReal (huv j).right_offReal)
  simpa only [expectedOrthogonalCharacteristicRatios,
    orthogonalCharacteristicRatios_diagonal_eq_anchored _ u v huv] using heq

theorem counting_law_eq_of_orthogonal_ratio_expectations
    (μ ν : ProbabilityMeasure AnchoredCountingState)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hμ : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) (μ : Measure AnchoredCountingState))
    (hν : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) (ν : Measure AnchoredCountingState))
    (h : ∀ (q : ℕ) (u v w : Fin q → ℂ), (∀ j, SameOpenHalfPlane (u j) (v j)) →
      (∀ j, SameOpenHalfPlane (w j) (v j)) →
      expectedOrthogonalCharacteristicRatios (μ : Measure AnchoredCountingState) u v w =
        expectedOrthogonalCharacteristicRatios (ν : Measure AnchoredCountingState) u v w) :
    anchoredCountingLaw μ = anchoredCountingLaw ν :=
  congrArg anchoredCountingLaw (anchored_law_eq_of_orthogonal_ratio_expectations μ ν ha hb hμ hν h)

end PolynomialWigner
