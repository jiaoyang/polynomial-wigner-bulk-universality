import PolynomialWigner.DiagonalCountingMeasure

/-! The full diagonal of the genuine weighted third product measure records
cubed integer atom multiplicities, without assuming simplicity. -/
noncomputable section
open scoped CompactlySupported ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem integral_full_diagonal_triple_of_bounded
    (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ) (hm : Measurable h)
    (C : ℝ) (hb : ∀x,‖h x‖ ≤ C) :
    (∫abc : ℝ×(ℝ×ℝ),if abc.1=abc.2.1 ∧ abc.1=abc.2.2 then h abc.1 else 0
      ∂μ.prod (μ.prod μ)) = ∫x,h x*(μ {x}).toReal^2 ∂μ := by
  classical
  have hi : Integrable
      (fun abc : ℝ×(ℝ×ℝ) => if abc.1=abc.2.1 ∧ abc.1=abc.2.2 then h abc.1 else 0)
      (μ.prod (μ.prod μ)) := by
    apply (integrable_const C).mono'
    · exact ((hm.comp measurable_fst).ite
        ((measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)).inter
          (measurableSet_eq_fun measurable_fst (measurable_snd.comp measurable_snd)))
        measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall (fun abc => by
        split_ifs
        · exact hb _
        · simpa using (norm_nonneg (h 0)).trans (hb 0))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  have he : (fun bc : ℝ×ℝ => if a=bc.1 ∧ a=bc.2 then h a else 0) =
      fun bc => ({a}:Set ℝ).indicator (fun _ => (1:ℝ)) bc.1 *
        ({a}:Set ℝ).indicator (fun _ => h a) bc.2 := by
    ext bc
    by_cases h1 : a=bc.1 <;> by_cases h2 : a=bc.2 <;>
      simp [Set.indicator_apply,h1,h2,eq_comm]
  dsimp only
  rw [he,integral_prod_mul,integral_indicator_const _ (measurableSet_singleton a),
    integral_indicator_const _ (measurableSet_singleton a)]
  simp only [measureReal_def,smul_eq_mul,mul_one]
  ring

theorem weightedCountingStateMeasure_full_diagonal_triple
    (s : AnchoredCountingState) (f : ℝ →C_c ℝ) :
    (∫abc : ℝ×(ℝ×ℝ),if abc.1=abc.2.2 ∧ abc.2.1=abc.2.2 then
      f abc.2.2/(nevanlinnaWeight abc.1*nevanlinnaWeight abc.2.1*nevanlinnaWeight abc.2.2) else 0
      ∂(weightedCountingStateMeasure s).prod
        ((weightedCountingStateMeasure s).prod (weightedCountingStateMeasure s))) =
      ∫x,f x*(s.val.1.measure {x}).toReal^2 ∂s.val.1.measure := by
  classical
  let h : ℝ → ℝ := fun x => f x/(nevanlinnaWeight x)^3
  have hw0 (x : ℝ) : nevanlinnaWeight x≠0 := by dsimp [nevanlinnaWeight]; positivity
  have hc : Continuous h := f.continuous.div (continuous_nevanlinnaWeight.pow 3)
    (fun x => pow_ne_zero _ (hw0 x))
  have hs : HasCompactSupport h := f.hasCompactSupport.mono (by
    intro x hx
    contrapose! hx
    simp [h,hx])
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have he : (fun abc : ℝ×(ℝ×ℝ) => if abc.1=abc.2.2 ∧ abc.2.1=abc.2.2 then
      f abc.2.2/(nevanlinnaWeight abc.1*nevanlinnaWeight abc.2.1*nevanlinnaWeight abc.2.2) else 0) =
      fun abc => if abc.1=abc.2.1 ∧ abc.1=abc.2.2 then h abc.1 else 0 := by
    funext ⟨a,b,c⟩
    dsimp only
    by_cases hac : a=c
    · subst c
      by_cases hab : a=b
      · subst b
        simp [h,pow_succ]
      · simp [hab,Ne.symm hab]
    · simp [hac]
  rw [he,integral_full_diagonal_triple_of_bounded _ h hc.measurable C hC]
  change (∫x,h x*(weightedCountingStateMeasure s {x}).toReal^2
    ∂s.val.1.measure.withDensity (fun x => ENNReal.ofReal (nevanlinnaWeight x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [weightedCountingStateMeasure_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg x)]
  simp only [smul_eq_mul,h]
  field_simp [hw0 x]
  <;> ring

theorem LocalCountingMeasure.integral_multiplicity_sq_eq_sum_cube
    (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) :
    (∫x,f x*(ξ.measure {x}).toReal^2 ∂ξ.measure) =
      ∑x∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset,
        (ξ.atomMultiplicity x:ℝ)^3*f x := by
  rw [ξ.integral_compact_eq_sum_atoms f.hasCompactSupport _ (by
    intro x hx
    have hf : f x=0 := Classical.byContradiction (fun h => hx (subset_tsupport f h))
    rw [hf,zero_mul])]
  apply Finset.sum_congr rfl
  intro x hx
  rw [ξ.measure_singleton_eq_multiplicity]
  simp only [ENNReal.toReal_natCast]
  ring

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.integral_multiplicity_sq_eq_sum_cube)
end BourgadeHuang
