import PolynomialWigner.WeightedProductCountingMeasure
import PolynomialWigner.SeparatedTensorDetermination

/-! All compact factorial tests of the actual joint particle measure, not
only separated tensor products, admit a genuine weighted-measure representation. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

def unweightCompactJointTest {q : ℕ} (φ : C_c((Fin q→ℝ),ℝ)) : C_c((Fin q→ℝ),ℝ) where
  toFun x := φ x/tensorNevanlinnaWeight x
  continuous_toFun := φ.continuous.div (continuous_tensorNevanlinnaWeight q)
    (fun x=>(tensorNevanlinnaWeight_pos x).ne')
  hasCompactSupport' := φ.hasCompactSupport.mono (by
    intro x hx
    contrapose! hx
    simp [hx])

def weightedFactorialTest {q : ℕ} (φ : C_c((Fin q→ℝ),ℝ)) (x : Fin q→ℝ) : ℝ :=
  if Function.Injective x then unweightCompactJointTest φ x else 0

lemma weightedFactorialTest_measurable {q : ℕ} (φ : C_c((Fin q→ℝ),ℝ)) :
    Measurable (weightedFactorialTest φ) :=
  (unweightCompactJointTest φ).continuous.measurable.ite
    (isOpen_injective_coordinates q).measurableSet measurable_const

lemma weightedFactorialTest_integrable {q : ℕ} (μ : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] (φ : C_c((Fin q→ℝ),ℝ)) : Integrable (weightedFactorialTest φ) μ := by
  have h := ((unweightCompactJointTest φ).continuous.integrable_of_hasCompactSupport
    (μ:=μ) (unweightCompactJointTest φ).hasCompactSupport).indicator
      (isOpen_injective_coordinates q).measurableSet
  apply h.congr
  exact Eventually.of_forall (fun x=>by simp [Set.indicator_apply,weightedFactorialTest])

lemma weightedFactorialTest_sample_integral {q : ℕ} (s : AnchoredCountingState)
    (φ : C_c((Fin q→ℝ),ℝ)) :
    (∫x,weightedFactorialTest φ x ∂Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) =
      factorialIntegral φ s.val.1 := by
  have he : weightedFactorialTest φ = fun x=>(if Function.Injective x then φ x else 0)/tensorNevanlinnaWeight x := by
    ext x
    by_cases hx : Function.Injective x <;> simp [weightedFactorialTest,unweightCompactJointTest,hx]
  rw [he,weightedCountingStateMeasure_pi_unweight]
  rfl

/-- Genuine expectation/Fubini for an arbitrary compact factorial statistic. -/
theorem weightedJointCountingMeasure_factorial_test {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (φ : C_c((Fin q→ℝ),ℝ)) :
    Integrable (fun s=>factorialIntegral φ s.val.1) ν ∧
      (∫x,weightedFactorialTest φ x ∂weightedJointCountingMeasure ν q) =
        ∫s,factorialIntegral φ s.val.1 ∂ν := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  have h := integral_bind_real ν
    (fun s=>Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s))
    (measurable_weightedCountingStateMeasure_pi q) _ (weightedFactorialTest_measurable φ)
    (weightedFactorialTest_integrable (weightedJointCountingMeasure ν q) φ)
    (fun s=>by
      letI : IsFiniteMeasure (Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) := by
        constructor
        rw [Measure.pi_univ]
        exact ENNReal.prod_lt_top (fun _ _=>measure_lt_top (weightedCountingStateMeasure s) _)
      exact weightedFactorialTest_integrable _ φ)
  simp only [weightedFactorialTest_sample_integral] at h
  simpa only [Set.indicator_apply,Set.mem_setOf_eq,weightedFactorialTest] using h

end PolynomialWigner
