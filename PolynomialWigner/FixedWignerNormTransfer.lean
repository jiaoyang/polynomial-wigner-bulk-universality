import PolynomialWigner.WignerTruncationCoupling
import PolynomialWigner.GrowingMomentOrder
import PolynomialWigner.WignerInputEvent

/-! A growing-order moment estimate for the actual centered truncation
implies a fixed operator-norm cutoff for the original Wigner input. -/
noncomputable section
open scoped BigOperators ENNReal Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner

 theorem l2ActionBound_tail_of_geometric_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N m : ℕ} (T : Ω → Matrix (Fin N) (Fin N) ℂ) {C : ℝ} (hC : 0<C)
    (hI : Integrable (fun ω=>‖T ω‖^(2*m)) μ)
    (hM : (∫ω,‖T ω‖^(2*m) ∂μ)≤(N:ℝ)*C^m) :
    μ.real {ω | ¬L2ActionBound (T ω) (Real.sqrt (2*C))}≤
      (N:ℝ)/(2:ℝ)^m := by
  have hR : 0<Real.sqrt (2*C) := Real.sqrt_pos.mpr (by positivity)
  have hmark := measure_abs_gt_le_moment (fun ω=>‖T ω‖) (2*m) hR
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using hI)
  simp only [abs_of_nonneg (norm_nonneg _)] at hmark
  have htail : μ.real {ω | Real.sqrt (2*C)<‖T ω‖}≤
      (∫ω,‖T ω‖^(2*m) ∂μ)/(Real.sqrt (2*C))^(2*m) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
    rw [ENNReal.toReal_ofReal (div_nonneg
      (integral_nonneg (fun ω=>pow_nonneg (norm_nonneg _) _)) (by positivity))] at hh
    exact hh
  calc
    _ ≤ μ.real {ω | Real.sqrt (2*C)<‖T ω‖} := by
      apply measureReal_mono (μ:=μ)
      intro ω hω
      by_contra hh
      exact hω ((l2ActionBound_opNorm _).mono (norm_nonneg _) (le_of_not_gt hh))
    _ ≤ (∫ω,‖T ω‖^(2*m) ∂μ)/(Real.sqrt (2*C))^(2*m) := htail
    _ ≤ ((N:ℝ)*C^m)/(Real.sqrt (2*C))^(2*m) :=
      div_le_div_of_nonneg_right hM (by positivity)
    _ = _ := by
      rw [pow_mul,Real.sq_sqrt (by positivity : 0≤2*C),mul_pow]
      field_simp
      ring

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The source moment constant is chosen before the tail exponent and the
matrix size.  Logarithmically growing moments produce a fixed cutoff. -/
 theorem fixed_operator_tail_of_truncation_moments {C : ℝ} (hC : 0<C)
    (hmom : ∀ᶠN in atTop,∀r:Fin k,∀m:ℕ,m≤Nat.sqrt N →
      Integrable (fun ω=>‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m)) μ ∧
      (∫ω,‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m) ∂μ)≤(N:ℝ)*C^m)
    (q : ℕ) :
    ∀ᶠN in atTop,μ.real {ω | ∃r:Fin k,
      ¬L2ActionBound (W.X N r ω) (2*(Real.sqrt (2*C)+1))}≤((N:ℝ)^q)⁻¹ := by
  filter_upwards [hmom,eventually_operatorTailOrder_le_sqrt (q+1),
    W.eventually_quarter_truncation_difference,
    W.quarterEntryDiskEvent_overwhelming (q+1),eventually_ge_atTop (max k 2)]
    with N hmN horder hcouple hdisk hN
  have hNpos : 0<N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast hNpos
  have hn2 : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hkN : (k:ℝ)≤N := by exact_mod_cast (show k≤N by omega)
  have hsingle (r:Fin k) :
      μ.real {ω | ¬L2ActionBound (W.truncatedMatrix N r (quarterEntryCutoff N) ω)
        (Real.sqrt (2*C))}≤((N:ℝ)^(q+2))⁻¹ := by
    obtain ⟨hI,hM⟩ := hmN r (operatorTailOrder (q+1) N) horder
    exact (l2ActionBound_tail_of_geometric_moment _ hC hI hM).trans
      (by simpa only [Nat.add_assoc] using operatorTailOrder_geometric_bound (q+1) hNpos)
  have hfamily : μ.real {ω | ∃r:Fin k,
      ¬L2ActionBound (W.truncatedMatrix N r (quarterEntryCutoff N) ω)
        (Real.sqrt (2*C))}≤((N:ℝ)^(q+1))⁻¹ := by
    have he : {ω | ∃r:Fin k,¬L2ActionBound
        (W.truncatedMatrix N r (quarterEntryCutoff N) ω) (Real.sqrt (2*C))}=
      ⋃r:Fin k,{ω | ¬L2ActionBound
        (W.truncatedMatrix N r (quarterEntryCutoff N) ω) (Real.sqrt (2*C))} := by
      ext ω; simp
    rw [he]
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ (k:ℝ)*((N:ℝ)^(q+2))⁻¹ := by
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (fun r (_:r∈Finset.univ)=>hsingle r)
      _ ≤ (N:ℝ)*((N:ℝ)^(q+2))⁻¹ := mul_le_mul_of_nonneg_right hkN (by positivity)
      _ = _ := by rw [show q+2=(q+1)+1 by omega,pow_succ]; field_simp <;> ring
  apply (W.measure_original_l2ActionBound_le_truncated (Real.sqrt_nonneg _) hcouple).trans
  calc
    _ ≤ 2*((N:ℝ)^(q+1))⁻¹ := by linarith
    _ ≤ (N:ℝ)*((N:ℝ)^(q+1))⁻¹ := mul_le_mul_of_nonneg_right hn2 (by positivity)
    _ = _ := by rw [pow_succ]; field_simp <;> ring

 theorem exists_fixed_operator_cutoff_of_truncation_moments
    (hmom : ∃C:ℝ,0<C ∧ ∀ᶠN in atTop,∀r:Fin k,∀m:ℕ,m≤Nat.sqrt N →
      Integrable (fun ω=>‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m)) μ ∧
      (∫ω,‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m) ∂μ)≤(N:ℝ)*C^m) :
    ∃R:ℝ,0<R ∧ ∀q:ℕ,∀ᶠN in atTop,
      μ.real {ω | ∃r:Fin k,¬L2ActionBound (W.X N r ω) R}≤((N:ℝ)^q)⁻¹ := by
  obtain ⟨C,hC,hm⟩ := hmom
  exact ⟨2*(Real.sqrt (2*C)+1),by positivity,
    fun q=>W.fixed_operator_tail_of_truncation_moments hC hm q⟩

/-- The fixed cutoff has overwhelming probability in the same extended-real
form used by the local-law events. -/
 theorem exists_fixed_operator_cutoff_probability_of_truncation_moments
    (hmom : ∃C:ℝ,0<C ∧ ∀ᶠN in atTop,∀r:Fin k,∀m:ℕ,m≤Nat.sqrt N →
      Integrable (fun ω=>‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m)) μ ∧
      (∫ω,‖W.truncatedMatrix N r (quarterEntryCutoff N) ω‖^(2*m) ∂μ)≤(N:ℝ)*C^m) :
    ∃R:ℝ,0<R ∧ ∀D:ℝ,0<D → ∀ᶠN in atTop,
      μ {ω | ∃r:Fin k,¬L2ActionBound (W.X N r ω) R}≤ENNReal.ofReal ((N:ℝ)^(-D)) := by
  obtain ⟨R,hR,hRtail⟩ := W.exists_fixed_operator_cutoff_of_truncation_moments hmom
  refine ⟨R,hR,fun D _=>?_⟩
  obtain ⟨q,hq⟩ := exists_nat_ge D
  filter_upwards [hRtail q,eventually_ge_atTop 1] with N ht hN
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hn0 : 0≤(N:ℝ) := Nat.cast_nonneg N
  have hreal : μ.real {ω | ∃r:Fin k,¬L2ActionBound (W.X N r ω) R}≤(N:ℝ)^(-D) := by
    apply ht.trans
    rw [←Real.rpow_natCast,←Real.rpow_neg hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg hq)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
    ENNReal.ofReal_le_ofReal hreal

end WignerInput
end PolynomialWigner
