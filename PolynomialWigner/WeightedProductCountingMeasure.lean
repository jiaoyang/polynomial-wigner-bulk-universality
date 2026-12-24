import PolynomialWigner.JointCountingTensorTests

/-! Exact product-density and arbitrary-test Fubini identities for the actual
weighted joint particle measure. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

def tensorNevanlinnaWeight {q : ℕ} (x : Fin q→ℝ) : ℝ := ∏j,nevanlinnaWeight (x j)

lemma tensorNevanlinnaWeight_pos {q : ℕ} (x : Fin q→ℝ) : 0<tensorNevanlinnaWeight x := by
  apply Finset.prod_pos
  intro j _
  dsimp [nevanlinnaWeight]
  positivity

lemma continuous_tensorNevanlinnaWeight (q : ℕ) : Continuous (@tensorNevanlinnaWeight q) :=
  continuous_finset_prod _ (fun j _=>continuous_nevanlinnaWeight.comp (continuous_apply j))

theorem weightedCountingStateMeasure_pi_eq_density (s : AnchoredCountingState) (q : ℕ) :
    Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s) =
      (Measure.pi (fun _ : Fin q=>s.val.1.measure)).withDensity
        (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x)) := by
  classical
  letI : MeasureSpace ℝ := ⟨s.val.1.measure⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite s.val.1.measure)
  apply Measure.pi_eq
  intro A hA
  let f : Fin q→ℝ→ℝ := fun j=>(A j).indicator nevanlinnaWeight
  have hi (j : Fin q) : Integrable (f j) (s.val.1.measure) := s.integrable_weight.indicator (hA j)
  have hn (j : Fin q) (x : ℝ) : 0≤f j x := by
    by_cases hx : x∈A j <;> simp [f,hx,nevanlinnaWeight_nonneg]
  have he : (Set.pi Set.univ A).indicator (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x)) =
      fun x : Fin q→ℝ=>ENNReal.ofReal (∏j,f j (x j)) := by
    ext x
    by_cases hx : ∀j,x j∈A j
    · simp [Set.indicator_apply,Set.mem_univ_pi,hx,f,tensorNevanlinnaWeight]
    · have hp : (∏j,f j (x j))=0 := by
        obtain ⟨j,hj⟩ := not_forall.mp hx
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f,hj])
      simp [Set.indicator_apply,Set.mem_univ_pi,hx,hp]
  have hip : Integrable (fun x : Fin q→ℝ=>∏j,f j (x j)) (Measure.pi (fun _ : Fin q=>s.val.1.measure)) :=
    Integrable.fintype_prod hi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),←lintegral_indicator (MeasurableSet.univ_pi hA),he]
  dsimp only
  rw [←ofReal_integral_eq_lintegral_ofReal hip
      (Eventually.of_forall (fun x=>Finset.prod_nonneg (fun j _=>hn j (x j))))]
  rw [show (∫x : Fin q→ℝ,∏j,f j (x j) ∂Measure.pi (fun _ : Fin q=>s.val.1.measure)) =
      ∏j,(∫x,f j x ∂s.val.1.measure) from integral_fintype_prod_eq_prod (Fin q) f,
    ENNReal.ofReal_prod_of_nonneg (fun j _=>integral_nonneg (hn j))]
  apply Finset.prod_congr rfl
  intro j _
  have hej : (A j).indicator (fun x=>ENNReal.ofReal (nevanlinnaWeight x)) =
      fun x=>ENNReal.ofReal (f j x) := by
    ext x
    by_cases hx : x∈A j <;> simp [f,Set.indicator_apply,hx]
  rw [weightedCountingStateMeasure,withDensity_apply _ (hA j),
    ←lintegral_indicator (hA j),hej]
  exact ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall (hn j))

/-- Weight cancellation for every actual product-measure observable. -/
theorem weightedCountingStateMeasure_pi_unweight (s : AnchoredCountingState) (q : ℕ)
    (φ : (Fin q→ℝ)→ℝ) :
    (∫x,φ x/tensorNevanlinnaWeight x ∂Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) =
      ∫x,φ x ∂Measure.pi (fun _ : Fin q=>s.val.1.measure) := by
  rw [weightedCountingStateMeasure_pi_eq_density,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_tensorNevanlinnaWeight q).measurable.ennreal_ofReal
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (tensorNevanlinnaWeight_pos x).le,smul_eq_mul]
  exact mul_div_cancel₀ _ (tensorNevanlinnaWeight_pos x).ne'

end PolynomialWigner
