import PolynomialWigner.EntryTruncation
import PolynomialWigner.WignerOperatorNorm
import PolynomialWigner.EntryEnvelopeL2

/-! Truncation of the actual Wigner entries preserves independence and
Hermitian symmetry. Arbitrarily high moments of the truncated matrix are
controlled by the fixed original second moment and the cutoff. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def truncatedMatrix (N : ℕ) (r : Fin k) (R : ℝ) (ω : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j=>centeredTruncateEntry μ R (fun x=>W.X N r x i j) ω

omit [IsProbabilityMeasure μ] in
theorem truncatedMatrix_measurable (N : ℕ) (r : Fin k) (R : ℝ) (i j : Fin N) :
    Measurable (fun ω=>W.truncatedMatrix N r R ω i j) :=
  measurable_centeredTruncateEntry μ R (W.measurable_entry N r i j)

theorem truncatedMatrix_centered (N : ℕ) (r : Fin k) (R : ℝ) (i j : Fin N) :
    (∫ω,W.truncatedMatrix N r R ω i j ∂μ)=0 :=
  integral_centeredTruncateEntry (W.entry_integrable N r i j) R

omit [IsProbabilityMeasure μ] in
theorem truncatedMatrix_independent (N : ℕ) (R : ℝ) :
    iIndepFun (fun a : EntryIndex k N => fun ω=>W.truncatedMatrix N a.1 R ω a.2.1.1 a.2.1.2) μ := by
  apply (W.independent_entries N).comp
    (fun a z=>truncateEntry R z-∫ω,truncateEntry R (W.X N a.1 ω a.2.1.1 a.2.1.2) ∂μ)
    (fun _=>(measurable_truncateEntry R).sub measurable_const)

omit [IsProbabilityMeasure μ] in
theorem truncatedMatrix_hermitian (N : ℕ) (r : Fin k) (R : ℝ) (ω : Ω) :
    (W.truncatedMatrix N r R ω).conjTranspose=W.truncatedMatrix N r R ω := by
  ext i j
  change star (centeredTruncateEntry μ R (fun x=>W.X N r x j i) ω)=
    centeredTruncateEntry μ R (fun x=>W.X N r x i j) ω
  simp only [centeredTruncateEntry,star_sub,Complex.star_def]
  rw [←integral_conj]
  congr 1
  · rw [W.entry_eq_star_transpose N r ω i j,truncateEntry_star]
    rfl
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [W.entry_eq_star_transpose N r x i j,truncateEntry_star]
    rfl

theorem norm_truncatedMatrix_entry_le (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R)
    (ω : Ω) (i j : Fin N) : ‖W.truncatedMatrix N r R ω i j‖≤2*R :=
  norm_centeredTruncateEntry_le μ hR _ _

theorem truncatedMatrix_moment_integrable (N : ℕ) (r : Fin k) {R : ℝ} (hR : 0≤R)
    (i j : Fin N) (p : ℕ) :
    Integrable (fun ω=>‖W.truncatedMatrix N r R ω i j‖^p) μ :=
  integrable_norm_centeredTruncateEntry_pow (W.measurable_entry N r i j) hR p

theorem truncatedMatrix_moment_le (N : ℕ) (hN : 0<N) (r : Fin k)
    {R : ℝ} (hR : 0≤R) (i j : Fin N) (p : ℕ) :
    (∫ω,‖W.truncatedMatrix N r R ω i j‖^(p+2) ∂μ)≤
      (2*R)^p*(4*W.entryMomentConstant 2/(N:ℝ)) := by
  apply (integral_norm_centeredTruncateEntry_pow_add_two_le
    (W.measurable_entry N r i j) (W.entry_integrable N r i j)
    (W.moment_integrable N r i j 2) hR p).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
  have hs := W.scaled_entry_moment_le 2 N hN r i j
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  simpa only [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤4)

omit [IsProbabilityMeasure μ] in
theorem truncation_bias_entry_le (N : ℕ) (hN : 0<N) (r : Fin k)
    {R : ℝ} (hR : 0<R) (i j : Fin N) (p : ℕ) :
    ‖∫ω,truncateEntry R (W.X N r ω i j) ∂μ‖≤
      ((Real.sqrt N)⁻¹^(p+1)*W.entryMomentConstant (p+1))/R^p := by
  apply (norm_integral_truncateEntry_le_tail_moment (W.entry_integrable N r i j)
    (W.centered N r i j) p (W.moment_integrable N r i j (p+1)) hR).trans
  exact div_le_div_of_nonneg_right (W.scaled_entry_moment_le (p+1) N hN r i j)
    (pow_nonneg hR.le _)

/-- On the literal no-truncation event, the only change is a deterministically
small mean matrix. -/
theorem l2ActionBound_truncation_difference (N : ℕ) (hN : 0<N) (r : Fin k)
    {R : ℝ} (hR : 0<R) (ω : Ω) (hω : ∀i j,‖W.X N r ω i j‖≤R) (p : ℕ) :
    L2ActionBound (W.X N r ω-W.truncatedMatrix N r R ω)
      ((N:ℝ)*(((Real.sqrt N)⁻¹^(p+1)*W.entryMomentConstant (p+1))/R^p)) := by
  apply l2ActionBound_of_entry_norm_le _ _ (by
    have := W.entryMomentConstant_nonneg (p+1)
    positivity)
  intro i j
  simpa only [Matrix.sub_apply,truncatedMatrix,centeredTruncateEntry,
    truncateEntry,if_pos (hω i j),sub_sub_cancel] using
    W.truncation_bias_entry_le N hN r hR i j p

/-- Uniform over all input labels and all matrix entries; this uses any fixed
original moment, independently of the later growing trace order. -/
theorem measure_truncation_event_le (N : ℕ) (hN : 0<N) {R : ℝ} (hR : 0<R) (p : ℕ) :
    μ {ω | ∃r : Fin k,∃i j : Fin N,R<‖W.X N r ω i j‖} ≤
      ENNReal.ofReal ((k:ℝ)*(N:ℝ)^2*
        (((Real.sqrt N)⁻¹^p*W.entryMomentConstant p)/R^p)) := by
  classical
  let A := ((Real.sqrt N)⁻¹^p*W.entryMomentConstant p)/R^p
  have hA : 0≤A := by
    have := W.entryMomentConstant_nonneg p
    dsimp [A]
    positivity
  have hm (a : Fin k × Fin N × Fin N) :
      μ {ω | R<‖W.X N a.1 ω a.2.1 a.2.2‖}≤ENNReal.ofReal A := by
    have hh := measure_abs_gt_le_moment (μ:=μ)
      (fun ω=>‖W.X N a.1 ω a.2.1 a.2.2‖) p hR
      (by simpa only [abs_of_nonneg (norm_nonneg _)] using W.moment_integrable N a.1 a.2.1 a.2.2 p)
    simp only [abs_of_nonneg (norm_nonneg _)] at hh
    exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (W.scaled_entry_moment_le p N hN a.1 a.2.1 a.2.2) (pow_nonneg hR.le _)))
  calc
    _ = μ (⋃a : Fin k × Fin N × Fin N,{ω | R<‖W.X N a.1 ω a.2.1 a.2.2‖}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑'a : Fin k × Fin N × Fin N, μ {ω | R<‖W.X N a.1 ω a.2.1 a.2.2‖} := measure_iUnion_le _
    _ ≤ ∑'_a : Fin k × Fin N × Fin N,ENNReal.ofReal A := ENNReal.tsum_le_tsum hm
    _ = _ := by
      rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hA)]
      congr 1
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      dsimp [A]
      ring

end WignerInput
end PolynomialWigner
