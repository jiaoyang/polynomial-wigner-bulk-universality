import PolynomialWigner.WignerTruncation
import PolynomialWigner.ShrinkingEntryCutoff

/-! The original Wigner matrices and their centered shrinking truncations
have operator distance at most one on an overwhelming event. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

 theorem quarterEntryCutoff_pos {N : ℕ} (hN : 0<N) : 0<quarterEntryCutoff N := by
  unfold quarterEntryCutoff
  exact inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)))

 theorem quarter_cutoff_sixth_bias_identity {N : ℕ} (hN : 0<N) (C : ℝ) :
    (N:ℝ)*(((Real.sqrt N)⁻¹^7*C)/(quarterEntryCutoff N)^6)=C/(N:ℝ) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hn
  have ht : 0<Real.sqrt (Real.sqrt (N:ℝ)) := Real.sqrt_pos.mpr hs
  have h6 : (Real.sqrt (Real.sqrt (N:ℝ)))^6=(Real.sqrt (N:ℝ))^3 := by
    rw [show 6=2*3 by norm_num,pow_mul,Real.sq_sqrt hs.le]
  simp only [quarterEntryCutoff,inv_pow]
  rw [div_inv_eq_mul,h6]
  field_simp
  rw [show (Real.sqrt (N:ℝ))^7=(Real.sqrt (N:ℝ))^3*((Real.sqrt (N:ℝ))^2)^2 by ring,
    Real.sq_sqrt hn.le]
  ring

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem eventually_quarter_truncation_difference :
    ∀ᶠN in atTop,∀ω∈W.entryDiskEvent N (quarterEntryCutoff N),∀r:Fin k,
      L2ActionBound (W.X N r ω-W.truncatedMatrix N r (quarterEntryCutoff N) ω) 1 := by
  have hc : ∀ᶠN:ℕ in atTop,W.entryMomentConstant 7≤(N:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hc,eventually_ge_atTop 1] with N hC hN
  intro ω hω r
  have hNpos : 0<N := by omega
  have hentry (i j:Fin N) : ‖W.X N r ω i j‖≤quarterEntryCutoff N := by
    by_cases hij : i≤j
    · exact hω (r,⟨(i,j),hij⟩)
    · have hh := hω (r,⟨(j,i),le_of_not_ge hij⟩)
      rw [W.entry_eq_star_transpose N r ω i j,norm_star]
      exact hh
  have hb := W.l2ActionBound_truncation_difference N hNpos r
    (quarterEntryCutoff_pos hNpos) ω hentry 6
  norm_num only [Nat.reduceAdd] at hb
  rw [quarter_cutoff_sixth_bias_identity hNpos] at hb
  exact hb.mono (div_nonneg (W.entryMomentConstant_nonneg 7) (Nat.cast_nonneg _))
    ((div_le_one (by exact_mod_cast hNpos : (0:ℝ)<N)).mpr hC)

 theorem eventually_measure_truncation_coupling (q : ℕ) :
    ∀ᶠN in atTop,μ.real {ω|∃r:Fin k,
      ¬L2ActionBound (W.X N r ω-W.truncatedMatrix N r (quarterEntryCutoff N) ω) 1}≤
        ((N:ℝ)^q)⁻¹ := by
  filter_upwards [W.eventually_quarter_truncation_difference,
    W.quarterEntryDiskEvent_overwhelming q] with N hN htail
  apply (measureReal_mono (μ:=μ) ?_).trans htail
  intro ω hω
  by_contra hn
  have hin : ω∈W.entryDiskEvent N (quarterEntryCutoff N) := by simpa using hn
  obtain ⟨r,hr⟩ := hω
  exact hr (hN ω hin r)

 theorem measure_original_l2ActionBound_le_truncated {N : ℕ} {R : ℝ} (hR : 0≤R)
    (hcouple : ∀ω∈W.entryDiskEvent N (quarterEntryCutoff N),∀r:Fin k,
      L2ActionBound (W.X N r ω-W.truncatedMatrix N r (quarterEntryCutoff N) ω) 1) :
    μ.real {ω|∃r:Fin k,¬L2ActionBound (W.X N r ω) (2*(R+1))}≤
      μ.real (W.entryDiskEvent N (quarterEntryCutoff N))ᶜ+
      μ.real {ω|∃r:Fin k,¬L2ActionBound (W.truncatedMatrix N r (quarterEntryCutoff N) ω) R} := by
  apply (measureReal_mono (μ:=μ) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hdisk : ω∈W.entryDiskEvent N (quarterEntryCutoff N)
  · right
    obtain ⟨r,hr⟩ := hω
    refine ⟨r,?_⟩
    intro ht
    have hh := ht.add (hcouple ω hdisk r) hR zero_le_one
    rw [add_sub_cancel] at hh
    exact hr hh
  · exact Or.inl hdisk

end WignerInput
end PolynomialWigner
