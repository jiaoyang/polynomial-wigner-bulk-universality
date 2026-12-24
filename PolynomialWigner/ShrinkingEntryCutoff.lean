import PolynomialWigner.ActualReplacementEvent

/-! A shrinking N⁻¹/⁴ entry disk holds with overwhelming probability. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner

def quarterEntryCutoff (N : ℕ) : ℝ := (Real.sqrt (Real.sqrt (N:ℝ)))⁻¹

theorem quarterEntryCutoff_eq_rpow (N : ℕ) : quarterEntryCutoff N=(N:ℝ)^(-(1/4:ℝ)) := by
  rw [quarterEntryCutoff,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg N),Real.rpow_neg (Nat.cast_nonneg N)]
  norm_num

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem entry_quarter_cutoff_tail [IsProbabilityMeasure μ] (q : ℕ) :
    ∀ᶠ N in atTop,∀ a : EntryIndex k N,
      μ.real {ω | quarterEntryCutoff N<‖W.entryTuple N ω a‖}≤((N:ℝ)^q)⁻¹ := by
  have hlarge : ∀ᶠ N : ℕ in atTop,W.entryMomentConstant (4*(q+1))≤(N:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hlarge,eventually_ge_atTop 1] with N hC hN a
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hn
  have ht : 0<Real.sqrt (Real.sqrt (N:ℝ)) := Real.sqrt_pos.2 hs
  have hp := W.entry_large_probability N (by omega) a.1 a.2.1.1 a.2.1.2
    (4*(q+1)) (Real.sqrt (Real.sqrt (N:ℝ))) ht
  have he : (Real.sqrt (N:ℝ))⁻¹*Real.sqrt (Real.sqrt (N:ℝ))=quarterEntryCutoff N := by
    dsimp [quarterEntryCutoff]
    field_simp
  rw [he] at hp
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
  rw [ENNReal.toReal_ofReal (div_nonneg (W.entryMomentConstant_nonneg _) (by positivity))] at hr
  change μ.real {ω | quarterEntryCutoff N<‖W.entryTuple N ω a‖}≤_ at hr
  apply hr.trans
  have hpow : (Real.sqrt (Real.sqrt (N:ℝ)))^(4*(q+1))=(N:ℝ)^(q+1) := by
    rw [show 4*(q+1)=2*(2*(q+1)) by omega,pow_mul,Real.sq_sqrt hs.le,
      pow_mul,Real.sq_sqrt hn.le]
  rw [hpow,div_eq_mul_inv]
  calc
    _ ≤ (N:ℝ)*((N:ℝ)^(q+1))⁻¹ := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

/-- The true O(N²) independent entry count is included in this tail. -/
theorem quarterEntryDiskEvent_overwhelming [IsProbabilityMeasure μ] (q : ℕ) :
    ∀ᶠ N in atTop,μ.real (W.entryDiskEvent N (quarterEntryCutoff N))ᶜ≤((N:ℝ)^q)⁻¹ := by
  filter_upwards [W.entry_quarter_cutoff_tail (q+3),eventually_ge_atTop (max k 1)] with N htail hN
  have hNk : (k:ℝ)≤N := by exact_mod_cast (le_max_left k 1).trans hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have he : (W.entryDiskEvent N (quarterEntryCutoff N))ᶜ=
      ⋃ a : EntryIndex k N,{ω | quarterEntryCutoff N<‖W.entryTuple N ω a‖} := by
    ext ω
    simp only [entryDiskEvent,Set.mem_compl_iff,Set.mem_setOf_eq,not_forall,not_le,Set.mem_iUnion]
  rw [he]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ (Fintype.card (EntryIndex k N):ℝ)*((N:ℝ)^(q+3))⁻¹ := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>htail a)
    _ ≤ ((k*N^2:ℕ):ℝ)*((N:ℝ)^(q+3))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryIndex_le k N) (by positivity)
    _ ≤ (N:ℝ)^3*((N:ℝ)^(q+3))⁻¹ := by
      push_cast
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hNk (sq_nonneg (N:ℝ))]
    _ = _ := by rw [pow_add]; field_simp; ring

/-- A stochastically bounded resolvent budget and the shrinking entry disk
have a simultaneous overwhelming event. -/
theorem quarterDisk_intersect_stochastic_tail [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : ∀ N ω,0≤M N ω)
    (hMsd : StochasticallyDominated μ M (fun _=>1))
    (ε : ℝ) (hε : 0<ε) (q : ℕ) :
    ∀ᶠ N in atTop,μ.real ({ω | M N ω≤(N:ℝ)^ε}∩W.entryDiskEvent N (quarterEntryCutoff N))ᶜ≤
      ((N:ℝ)^q)⁻¹ := by
  filter_upwards [hMsd.2 ε (q+1) hε (by positivity),
    W.quarterEntryDiskEvent_overwhelming (q+1),eventually_ge_atTop 2] with N hprob hdisk hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hp : μ.real {ω | (N:ℝ)^ε<M N ω}≤((N:ℝ)^(q+1))⁻¹ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn.le _)] at hh
    simpa only [mul_one,abs_of_nonneg (hM N _),Real.rpow_neg hn.le,
      show (q:ℝ)+1=((q+1:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast] using hh
  have he : ({ω | M N ω≤(N:ℝ)^ε}:Set Ω)ᶜ={ω | (N:ℝ)^ε<M N ω} := by
    ext ω
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_le]
  rw [Set.compl_inter,he]
  apply (measureReal_union_le _ _).trans
  calc
    _ ≤ 2*((N:ℝ)^(q+1))⁻¹ := by linarith
    _ ≤ (N:ℝ)*((N:ℝ)^(q+1))⁻¹ := mul_le_mul_of_nonneg_right hn2 (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

end WignerInput
end PolynomialWigner
