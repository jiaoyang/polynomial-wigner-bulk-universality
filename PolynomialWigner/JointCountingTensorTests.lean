import PolynomialWigner.JointSineLocalDensity
import PolynomialWigner.FactorialTopology

/-! Compact tensor tests of the weighted joint measure are actual expected
particle statistics. Separated tests identify the factorial sine density. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

def unweightCompactTest (f : ℝ →C_c ℝ) : ℝ →C_c ℝ where
  toFun x := f x/nevanlinnaWeight x
  continuous_toFun := f.continuous.div continuous_nevanlinnaWeight (fun x=>by
    dsimp [nevanlinnaWeight]; positivity)
  hasCompactSupport' := f.hasCompactSupport.mono (by
    intro x hx
    contrapose! hx
    simp [hx])

lemma integrable_compact_tensor {q : ℕ} (μ : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] (f : Fin q→ℝ →C_c ℝ) :
    Integrable (fun t=>∏j,f j (t j)) μ := by
  choose C hC using fun j=>(f j).hasCompactSupport.exists_bound_of_continuous (f j).continuous
  apply (integrable_const (∏j,C j)).mono'
  · exact (continuous_finset_prod _ (fun j _=>(f j).continuous.comp (continuous_apply j))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [norm_prod]
    exact Finset.prod_le_prod (fun j _=>norm_nonneg _) (fun j _=>hC j _)

lemma weightedCountingStateMeasure_compact (s : AnchoredCountingState) (f : ℝ →C_c ℝ) :
    (∫t,unweightCompactTest f t ∂weightedCountingStateMeasure s) = ∫t,f t ∂s.val.1.measure := by
  rw [weightedCountingStateMeasure,integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  dsimp only [unweightCompactTest,CompactlySupportedContinuousMap.coe_mk,
    ContinuousMap.coe_mk]
  rw [ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg t),smul_eq_mul]
  have hw : nevanlinnaWeight t≠0 := by dsimp [nevanlinnaWeight]; positivity
  exact mul_div_cancel₀ _ hw

theorem weightedJointCountingMeasure_compact_tensor {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : Fin q→ℝ →C_c ℝ) :
    Integrable (fun s=>∏j,(∫t,f j t ∂s.val.1.measure)) ν ∧
      (∫t,∏j,f j (t j)/nevanlinnaWeight (t j) ∂weightedJointCountingMeasure ν q) =
        ∫s,∏j,(∫t,f j t ∂s.val.1.measure) ∂ν := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  let g : Fin q→ℝ →C_c ℝ := fun j=>unweightCompactTest (f j)
  have hm : Measurable (fun t : Fin q→ℝ=>∏j,g j (t j)) :=
    (continuous_finset_prod _ (fun j _=>(g j).continuous.comp (continuous_apply j))).measurable
  have h := integral_bind_real ν
    (fun s=>Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s))
    (measurable_weightedCountingStateMeasure_pi q) _ hm
    (integrable_compact_tensor (weightedJointCountingMeasure ν q) g)
    (fun s=>by
      letI : IsFiniteMeasure (Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) := by
        constructor
        rw [Measure.pi_univ]
        exact ENNReal.prod_lt_top (fun _ _=>measure_lt_top (weightedCountingStateMeasure s) _)
      exact integrable_compact_tensor _ g)
  have hp (s : AnchoredCountingState) :
      (∫t : Fin q→ℝ,∏j,g j (t j) ∂Measure.pi (fun _ : Fin q=>weightedCountingStateMeasure s)) =
        ∏j,(∫t,f j t ∂s.val.1.measure) := by
    letI : MeasureSpace ℝ := ⟨weightedCountingStateMeasure s⟩
    letI : IsFiniteMeasure (volume : Measure ℝ) := weightedCountingStateMeasure_finite s
    calc
      _ = ∏j,(∫t : ℝ,g j t ∂weightedCountingStateMeasure s) :=
        integral_fintype_prod_eq_prod (Fin q) (fun j (t : ℝ)=>g j t)
      _ = _ := Finset.prod_congr rfl (fun j _=>weightedCountingStateMeasure_compact s (f j))
  simp only [hp] at h
  exact h

lemma factorialIntegral_separated_tensor {q : ℕ} (ξ : LocalCountingMeasure)
    (f : Fin q→ℝ →C_c ℝ)
    (hsep : ∀x : Fin q→ℝ,(∀j,x j∈tsupport (f j)) → Function.Injective x) :
    factorialIntegral (fun x=>∏j,f j (x j)) ξ = ∏j,(∫t,f j t ∂ξ.measure) := by
  classical
  letI : MeasureSpace ℝ := ⟨ξ.measure⟩
  letI : SigmaFinite (volume : Measure ℝ) := inferInstanceAs (SigmaFinite ξ.measure)
  change (∫x : Fin q→ℝ,if Function.Injective x then ∏j,f j (x j) else 0
    ∂Measure.pi (fun _ : Fin q=>ξ.measure)) = _
  have he : (fun x : Fin q→ℝ=>if Function.Injective x then ∏j,f j (x j) else 0) =
      fun x=>∏j,f j (x j) := by
    ext x
    split_ifs with hx
    · rfl
    · have hz : ¬∀j,x j∈tsupport (f j) := fun h=>hx (hsep x h)
      obtain ⟨j,hj⟩ := not_forall.mp hz
      have hf : f j (x j)=0 := Classical.byContradiction (fun h=>hj (subset_tsupport (f j) h))
      exact (Finset.prod_eq_zero (f:=fun j=>f j (x j)) (Finset.mem_univ j) hf).symm
  rw [he]
  exact integral_fintype_prod_eq_prod (Fin q) (fun j (t : ℝ)=>f j t)

/-- Genuine expected factorial statistics agree with the sine determinant on
all separated compact tensors; no determinantal-process axiom is used. -/
theorem expected_factorial_separated_tensor_sine {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : Fin q→ℝ →C_c ℝ)
    (hsep : ∀x : Fin q→ℝ,(∀j,x j∈tsupport (f j)) → Function.Injective x) :
    Integrable (fun s=>factorialIntegral (fun x=>∏j,f j (x j)) s.val.1) ν ∧
      (∫s,factorialIntegral (fun x=>∏j,f j (x j)) s.val.1 ∂ν) =
        ∫x : Fin q→ℝ,(∏j,f j (x j))*(Matrix.det (fun i j=>complexSineKernel (x i) (x j))).re := by
  simp_rw [factorialIntegral_separated_tensor _ f hsep]
  obtain ⟨hi,heq⟩ := weightedJointCountingMeasure_compact_tensor ν ha he f
  exact ⟨hi,heq.symm.trans (jointCounting_tensor_sine_density ν hh ha he f hsep)⟩

end PolynomialWigner
