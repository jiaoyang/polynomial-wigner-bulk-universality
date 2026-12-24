import PolynomialWigner.JointCountingFactorialTests

/-! Separated tensor boundary identities imply the complete factorial-density
formula for every compact continuous test. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

def reweightCompactTest (f : ℝ →C_c ℝ) : ℝ →C_c ℝ where
  toFun x := f x*nevanlinnaWeight x
  continuous_toFun := f.continuous.mul continuous_nevanlinnaWeight
  hasCompactSupport' := f.hasCompactSupport.mul_right

theorem expected_factorial_of_tensor_density {q : ℕ}
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (ρ : (Fin q→ℝ)→ℝ) (hρ : Measurable ρ) (hρ0 : ∀x,0≤ρ x)
    (hzero : ∀x,¬Function.Injective x → ρ x=0)
    [IsFiniteMeasure ((volume : Measure (Fin q→ℝ)).withDensity
      (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x*ρ x)))]
    (htensor : ∀f : Fin q→ℝ →C_c ℝ,
      (∀x : Fin q→ℝ,(∀j,x j∈tsupport (f j)) → Function.Injective x) →
      (∫t,∏j,f j (t j)/nevanlinnaWeight (t j) ∂weightedJointCountingMeasure ν q) =
        ∫x : Fin q→ℝ,(∏j,f j (x j))*ρ x)
    (φ : C_c((Fin q→ℝ),ℝ)) :
    Integrable (fun s=>factorialIntegral φ s.val.1) ν ∧
      (∫s,factorialIntegral φ s.val.1 ∂ν)=∫x : Fin q→ℝ,φ x*ρ x := by
  letI := isFiniteMeasure_weightedJointCountingMeasure ν ha he q
  let μ := weightedJointCountingMeasure ν q
  let κ := (volume : Measure (Fin q→ℝ)).withDensity
    (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x*ρ x))
  have hkmeas : Measurable (fun x=>ENNReal.ofReal (tensorNevanlinnaWeight x*ρ x)) :=
    ((continuous_tensorNevanlinnaWeight q).measurable.mul hρ).ennreal_ofReal
  have hkn (x : Fin q→ℝ) : 0≤tensorNevanlinnaWeight x*ρ x :=
    mul_nonneg (tensorNevanlinnaWeight_pos x).le (hρ0 x)
  have heq : μ.restrict {x|Function.Injective x}=κ.restrict {x|Function.Injective x} := by
    apply restrict_injective_eq_of_separated_tensor_integrals
    intro f hsep
    let g : Fin q→ℝ →C_c ℝ := fun j=>reweightCompactTest (f j)
    have hg : ∀x : Fin q→ℝ,(∀j,x j∈tsupport (g j)) → Function.Injective x := by
      intro x hx
      apply hsep x
      intro j
      exact tsupport_mul_subset_left (hx j)
    have h := htensor g hg
    have hl : (fun t : Fin q→ℝ=>∏j,g j (t j)/nevanlinnaWeight (t j)) =
        fun t=>∏j,f j (t j) := by
      ext t
      apply Finset.prod_congr rfl
      intro j _
      exact mul_div_cancel_right₀ _ (by dsimp [nevanlinnaWeight]; positivity)
    rw [hl] at h
    rw [h]
    dsimp only [κ]
    rw [integral_withDensity_eq_integral_toReal_smul hkmeas
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [ENNReal.toReal_ofReal (hkn x),smul_eq_mul]
    simp only [g,reweightCompactTest,CompactlySupportedContinuousMap.coe_mk,
      ContinuousMap.coe_mk,Finset.prod_mul_distrib,tensorNevanlinnaWeight]
    ring
  have hI := congrArg (fun m : Measure (Fin q→ℝ)=>∫x,unweightCompactJointTest φ x ∂m) heq
  dsimp only at hI
  rw [←integral_indicator (isOpen_injective_coordinates q).measurableSet,
    ←integral_indicator (isOpen_injective_coordinates q).measurableSet] at hI
  have hIf : (∫x,weightedFactorialTest φ x ∂μ)=(∫x,weightedFactorialTest φ x ∂κ) := by
    have hf : {x : Fin q→ℝ|Function.Injective x}.indicator (fun x=>unweightCompactJointTest φ x) =
        weightedFactorialTest φ := by
      ext x
      simp [Set.indicator_apply,weightedFactorialTest]
    rwa [hf] at hI
  have htarget : (∫x,weightedFactorialTest φ x ∂κ)=∫x : Fin q→ℝ,φ x*ρ x := by
    dsimp only [κ]
    rw [integral_withDensity_eq_integral_toReal_smul hkmeas
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [ENNReal.toReal_ofReal (hkn x),smul_eq_mul]
    by_cases hx : Function.Injective x
    · simp only [weightedFactorialTest,hx,↓reduceIte,unweightCompactJointTest,
        CompactlySupportedContinuousMap.coe_mk,ContinuousMap.coe_mk]
      field_simp [(tensorNevanlinnaWeight_pos x).ne']
      ring
    · simp [weightedFactorialTest,hx,hzero x hx]
  obtain ⟨hi,hb⟩ := weightedJointCountingMeasure_factorial_test ν ha he φ
  exact ⟨hi,hb.symm.trans (hIf.trans htarget)⟩

end PolynomialWigner
