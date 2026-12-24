import PolynomialWigner.WeightedJointCountingMeasure
import PolynomialWigner.LoopEquations

/-! The diagonal of the actual weighted second tensor measure records squared
integer multiplicities. The identities hold before any simplicity assumption. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

lemma integral_diagonal_prod_of_bounded (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ℝ → ℝ) (hm : Measurable h) (C : ℝ) (hb : ∀x,‖h x‖≤C) :
    (∫ab : ℝ×ℝ,if ab.1=ab.2 then h ab.1 else 0 ∂μ.prod μ) =
      ∫x,h x*(μ {x}).toReal ∂μ := by
  classical
  have hi : Integrable (fun ab : ℝ×ℝ => if ab.1=ab.2 then h ab.1 else 0) (μ.prod μ) := by
    apply (integrable_const C).mono'
    · exact ((hm.comp measurable_fst).ite
        (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall (fun ab => by
        split_ifs
        · exact hb _
        · simpa using (norm_nonneg (h 0)).trans (hb 0))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have he : (fun y : ℝ => if x=y then h x else 0) = ({x}:Set ℝ).indicator (fun _=>h x) := by
    ext y
    simp [Set.indicator_apply,eq_comm]
  dsimp only
  rw [he,integral_indicator_const _ (measurableSet_singleton x)]
  simp [measureReal_def,mul_comm]

theorem weightedCountingStateMeasure_singleton (s : AnchoredCountingState) (x : ℝ) :
    weightedCountingStateMeasure s {x} =
      ENNReal.ofReal (nevanlinnaWeight x)*s.val.1.measure {x} := by
  rw [weightedCountingStateMeasure,withDensity_apply _ (measurableSet_singleton x)]
  simp [mul_comm]

/-- Unweighting the actual diagonal produces the multiplicity-square measure. -/
theorem weightedCountingStateMeasure_diagonal (s : AnchoredCountingState)
    (f : ℝ →C_c ℝ) :
    (∫ab : ℝ×ℝ,if ab.1=ab.2 then
      f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0
      ∂(weightedCountingStateMeasure s).prod (weightedCountingStateMeasure s)) =
      ∫x,f x*(s.val.1.measure {x}).toReal ∂s.val.1.measure := by
  classical
  let h : ℝ → ℝ := fun x => f x/(nevanlinnaWeight x*nevanlinnaWeight x)
  have hw0 (x : ℝ) : nevanlinnaWeight x≠0 := by dsimp [nevanlinnaWeight]; positivity
  have hc : Continuous h := (f.continuous.div
    (continuous_nevanlinnaWeight.mul continuous_nevanlinnaWeight) (fun x=>mul_ne_zero (hw0 x) (hw0 x)))
  have hs : HasCompactSupport h := f.hasCompactSupport.mono (by
    intro x hx
    contrapose! hx
    simp [h,hx])
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have he : (fun ab : ℝ×ℝ => if ab.1=ab.2 then
      f ab.1/(nevanlinnaWeight ab.1*nevanlinnaWeight ab.2) else 0) =
      fun ab : ℝ×ℝ => if ab.1=ab.2 then h ab.1 else 0 := by
    ext ab
    split_ifs with ha
    · simp [ha,h]
    · rfl
  rw [he,integral_diagonal_prod_of_bounded _ h hc.measurable C hC]
  change (∫x,h x*(weightedCountingStateMeasure s {x}).toReal
    ∂s.val.1.measure.withDensity (fun x=>ENNReal.ofReal (nevanlinnaWeight x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    continuous_nevanlinnaWeight.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [weightedCountingStateMeasure_singleton,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (nevanlinnaWeight_nonneg x)]
  simp only [smul_eq_mul,h]
  field_simp [hw0 x]
  <;> ring

theorem LocalCountingMeasure.integral_compact_eq_sum_atoms
    (ξ : LocalCountingMeasure) {K : Set ℝ} (hK : IsCompact K)
    (f : ℝ → ℝ) (hs : ∀x,x∉K → f x=0) :
    (∫x,f x ∂ξ.measure) = ∑x∈(ξ.finite_atoms_inter_compact hK).toFinset,
      (ξ.measure {x}).toReal*f x := by
  classical
  have he : K.indicator f=f := by
    ext x
    by_cases hx : x∈K
    · simp [hx]
    · simp [hx,hs x hx]
  calc
    (∫x,f x ∂ξ.measure) = ∫x,f x ∂ξ.measure.restrict K := by
      rw [← integral_indicator hK.measurableSet,he]
    _ = _ := by
      rw [ξ.restrict_compact_eq_sum_dirac hK,
        integral_finset_sum_measure (fun x _ => integrable_dirac.smul_measure
          (isCompact_singleton.measure_lt_top.ne)),]
      simp only [integral_smul_measure,integral_dirac,smul_eq_mul]

theorem LocalCountingMeasure.integral_multiplicity_eq_sum_sq
    (ξ : LocalCountingMeasure) (f : ℝ →C_c ℝ) :
    (∫x,f x*(ξ.measure {x}).toReal ∂ξ.measure) =
      ∑x∈(ξ.finite_atoms_inter_compact f.hasCompactSupport).toFinset,
        (ξ.atomMultiplicity x : ℝ)^2*f x := by
  rw [(_root_.PolynomialWigner.LocalCountingMeasure.integral_compact_eq_sum_atoms ξ) f.hasCompactSupport _ (by
    intro x hx
    have hf : f x=0 := Classical.byContradiction (fun h=>hx (subset_tsupport f h))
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
  LocalCountingMeasure.integral_compact_eq_sum_atoms
  LocalCountingMeasure.integral_multiplicity_eq_sum_sq)
end BourgadeHuang
