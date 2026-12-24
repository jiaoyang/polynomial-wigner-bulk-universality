import PolynomialWigner.SimplicityFromDiagonalMoments
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Simplicity is a Borel event in the genuine vague topology. The proof uses
measurable finite restrictions and their actual diagonal product measures. -/
noncomputable section
open scoped BigOperators Topology CompactlySupported ENNReal
open MeasureTheory Filter Set
namespace PolynomialWigner
set_option maxHeartbeats 900000

theorem measurable_bounded_real_integral_family {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (K : Ω → Measure X)
    [∀s,IsFiniteMeasure (K s)] (hK : Measurable K)
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀x,‖f x‖≤C) :
    Measurable (fun s=>∫x,f x ∂K s) := by
  have hi (s:Ω) : Integrable f (K s) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)
  have he : (fun s=>∫x,f x ∂K s) =
      fun s=>(∫⁻x,ENNReal.ofReal (f x) ∂K s).toReal-
        (∫⁻x,ENNReal.ofReal (-f x) ∂K s).toReal := by
    ext s
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi s)
  rw [he]
  exact (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hK)).sub
    (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp hK))

theorem LocalCountingMeasure.measurable_restrict_compact_prod {K : Set ℝ} (hK : IsCompact K) :
    Measurable (fun ξ:LocalCountingMeasure=>(ξ.measure.restrict K).prod (ξ.measure.restrict K)) := by
  let F : LocalCountingMeasure → FiniteMeasure ℝ := fun ξ=>⟨ξ.measure.restrict K,
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩⟩
  have hf : Measurable F := (LocalCountingMeasure.measurable_restrict_compact hK).subtype_mk
  exact FiniteMeasure.measurable_prod.comp (hf.prodMk hf)

theorem LocalCountingMeasure.diagonal_integral_restrict (ξ : LocalCountingMeasure)
    (f : ℝ →C_c ℝ) :
    (∫ab:ℝ×ℝ,if ab.1=ab.2 then f ab.1 else 0
      ∂(ξ.measure.restrict (tsupport f)).prod (ξ.measure.restrict (tsupport f))) =
      ∫x,f x*(ξ.measure {x}).toReal ∂ξ.measure := by
  letI simpleRestrictionFinite : IsFiniteMeasure (ξ.measure.restrict (tsupport f)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact f.hasCompactSupport.measure_lt_top⟩
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  rw [integral_diagonal_prod_of_bounded _ f f.continuous.measurable C hC,
    ← integral_indicator f.hasCompactSupport.measurableSet]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x∈tsupport f
  · rw [Set.indicator_of_mem hx,Measure.restrict_apply (measurableSet_singleton x),
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)]
  · have hz : f x=0 := Classical.byContradiction (fun h=>hx (subset_tsupport f h))
    simp [hx,hz]

theorem LocalCountingMeasure.measurable_multiplicity_integral (f : ℝ →C_c ℝ) :
    Measurable (fun ξ:LocalCountingMeasure=>∫x,f x*(ξ.measure {x}).toReal ∂ξ.measure) := by
  let K : LocalCountingMeasure → Measure (ℝ×ℝ) := fun ξ=>
    (ξ.measure.restrict (tsupport f)).prod (ξ.measure.restrict (tsupport f))
  letI simpleDiagonalRestrictionFinite (ξ:LocalCountingMeasure) :
      IsFiniteMeasure (ξ.measure.restrict (tsupport f)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact f.hasCompactSupport.measure_lt_top⟩
  haveI simpleDiagonalProductFinite (ξ:LocalCountingMeasure) : IsFiniteMeasure (K ξ) := by
    dsimp [K]
    infer_instance
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hm : Measurable (fun ab:ℝ×ℝ=>if ab.1=ab.2 then f ab.1 else 0) :=
    (f.continuous.measurable.comp measurable_fst).ite
      (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
  have hb (ab:ℝ×ℝ) : ‖if ab.1=ab.2 then f ab.1 else 0‖≤C := by
    split_ifs
    · exact hC _
    · simpa using (norm_nonneg (f 0)).trans (hC 0)
  have h := measurable_bounded_real_integral_family K
    (LocalCountingMeasure.measurable_restrict_compact_prod f.hasCompactSupport) _ hm C hb
  convert h using 1
  ext ξ
  exact ((_root_.PolynomialWigner.LocalCountingMeasure.diagonal_integral_restrict ξ) f).symm

theorem measurable_multiplicityExcess (f : ℝ →C_c ℝ) :
    Measurable (fun ξ:LocalCountingMeasure=>multiplicityExcess ξ f) :=
  (LocalCountingMeasure.measurable_multiplicity_integral f).sub (continuous_linearStatistic f).measurable

theorem multiplicityExcess_zero_of_simple (ξ : LocalCountingMeasure)
    (hs : ∀x:ℝ,ξ.measure {x}≤1) (f : ℝ →C_c ℝ) : multiplicityExcess ξ f=0 := by
  classical
  rw [multiplicityExcess_eq_sum]
  apply Finset.sum_eq_zero
  intro x hx
  have hn : ξ.atomMultiplicity x≤1 := by
    have h := hs x
    rw [ξ.measure_singleton_eq_multiplicity] at h
    exact_mod_cast h
  have hz : ξ.atomMultiplicity x=0 ∨ ξ.atomMultiplicity x=1 := by omega
  rcases hz with hz | hz <;> simp [hz]

theorem LocalCountingMeasure.simple_iff_excess_zero (ξ : LocalCountingMeasure) :
    (∀x:ℝ,ξ.measure {x}≤1) ↔ ∀n:ℕ,multiplicityExcess ξ (compactIntervalCutoff (n:ℝ))=0 := by
  constructor
  · intro hs n
    exact multiplicityExcess_zero_of_simple ξ hs _
  · intro h x
    obtain ⟨n,hn⟩ := exists_nat_ge |x|
    apply ξ.singleton_le_one_of_excess_zero (compactIntervalCutoff (n:ℝ))
      (fun t=>(intervalCutoff_mem_Icc (n:ℝ) t).1) (h n)
    change 0 < intervalCutoff (n:ℝ) x
    rw [intervalCutoff_eq_one (abs_le.mp hn)]
    norm_num

/-- The actual simplicity event is measurable for the vague Borel structure. -/
theorem LocalCountingMeasure.measurableSet_simple :
    MeasurableSet {ξ:LocalCountingMeasure | ∀x:ℝ,ξ.measure {x}≤1} := by
  have he : {ξ:LocalCountingMeasure | ∀x:ℝ,ξ.measure {x}≤1} =
      ⋂n:ℕ,{ξ:LocalCountingMeasure | multiplicityExcess ξ (compactIntervalCutoff (n:ℝ))=0} := by
    ext ξ
    simpa only [Set.mem_setOf_eq,Set.mem_iInter] using (_root_.PolynomialWigner.LocalCountingMeasure.simple_iff_excess_zero ξ)
  rw [he]
  exact MeasurableSet.iInter (fun n=>measurableSet_eq_fun
    (measurable_multiplicityExcess _) measurable_const)

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  LocalCountingMeasure.diagonal_integral_restrict
  LocalCountingMeasure.measurableSet_simple
  LocalCountingMeasure.measurable_multiplicity_integral
  LocalCountingMeasure.measurable_restrict_compact_prod
  LocalCountingMeasure.simple_iff_excess_zero)
end BourgadeHuang
