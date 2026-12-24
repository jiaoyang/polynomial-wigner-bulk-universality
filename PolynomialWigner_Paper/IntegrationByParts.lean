import PolynomialWigner_Paper.Leading

noncomputable section
open Matrix MeasureTheory
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    (P : Pencil k d) (z w : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1100000

theorem linearMeas {F : Family k N} (hf : Genuine F) : Measurable (linearPart W F) := by
  apply Finset.measurable_sum
  intro v _
  exact ((Complex.measurable_ofReal.comp ((measurable_entryCoordinate v.2).comp
    (measurable_pi_apply v.1))).mul (hf.1 v (0,0)).measurable).sub
    (measurable_const.mul (hf.1 v (firstOrder v.2)).measurable)

theorem extractFirst (hn : 0 < N) (L : ℕ) (hL : 1 ≤ L) (v : Coord k N)
    (J : ℕ × ℕ → ℂ) :
    (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N v.1 v.2 q * J q) =
      W.entryCoordinateVariance N v * J (firstOrder v.2) +
        ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q * J q := by
  rw [W.entryCumulant_extract_leading _ _ _ _ hL]
  have h := W.entryCumulantCoefficient_crossed N hn v.1 v.2
  unfold firstOrder WignerInput.entryCoordinateVariance
  cases hv : v.2 <;> simp [hv] at h ⊢ <;> simp [h]

variable [IsProbabilityMeasure μ]
theorem integralLinear {F : Family k N} (hf : Genuine F) (hn : 0 < N) (L : ℕ) (hL : 1 ≤ L)
    {b : ℝ} {s : ℕ} (hp : ∀ v, ∀ q ∈ cumulantRectangle (L,L), ∀ x,
      ‖F v q x‖ ≤ b * scaledEntryEnvelope N x^s) :
    Integrable (fun ω => linearPart W F (W.entryTuple N ω)) μ ∧
    (∫ ω, linearPart W F (W.entryTuple N ω) ∂μ) =
      nonlinear W L F + ∑ v, remainder W L F v := by
  have hi (v : Coord k N) : Integrable (fun ω => weightedEntry F v (W.entryTuple N ω)) μ := by
    have hm := W.complexEntryCoordinate_measurable v.2 N v.1.1 v.1.2.1.1 v.1.2.1.2
    have hm' := (hf.1 v (0,0)).measurable.comp (W.measurable_entryTuple N)
    apply scaledMono W (hm.mul hm').aestronglyMeasurable (N:=N) (b:=b) (s:=s+1)
    intro ω
    let x := W.entryTuple N ω
    have he : ‖(entryCoordinate v.2 (x v.1):ℂ)‖ ≤ scaledEntryEnvelope N x :=
      (norm_entryCoordinate_le _ _).trans ((norm_le_entryNormEnvelope x _).trans
        (le_mul_of_one_le_left (zero_le_one.trans (entryNormEnvelope_one_le x))
          (by exact_mod_cast hn)))
    change ‖(entryCoordinate v.2 (x v.1):ℂ) * F v (0,0) x‖ ≤ _
    rw [norm_mul,pow_succ,← mul_assoc,mul_comm _ ‖F v (0,0) x‖]
    exact mul_le_mul (hp v (0,0) (by simp) x) he (norm_nonneg _) ((norm_nonneg _).trans (hp v (0,0) (by simp) x))
  have hd (v : Coord k N) : Integrable (fun ω => W.entryCoordinateVariance N v *
      F v (firstOrder v.2) (W.entryTuple N ω)) μ := by
    apply Integrable.const_mul
    have hq : firstOrder v.2 ∈ cumulantRectangle (L,L) := by
      cases h : v.2 <;> simp [firstOrder,hL]
    exact scaledMono W (((hf.1 v _).measurable.comp (W.measurable_entryTuple N)).aestronglyMeasurable)
      (fun ω => hp _ _ hq (W.entryTuple N ω))
  have ht (v : Coord k N) (_ : v ∈ Finset.univ) : Integrable (fun ω =>
      weightedEntry F v (W.entryTuple N ω) -
        W.entryCoordinateVariance N v * F v (firstOrder v.2) (W.entryTuple N ω)) μ :=
    (hi v).sub (hd v)
  unfold linearPart
  refine ⟨integrable_finset_sum _ ht,?_⟩
  rw [integral_finset_sum _ ht,nonlinear,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_sub (hi v) (hd v),integral_const_mul,remainder,
    extractFirst W hn L hL v (fun q => ∫ ω, F v q (W.entryTuple N ω) ∂μ)]
  unfold weightedEntry
  ring

def leadingAt (N : ℕ) (m n : ℕ) (ω : Ω) :=
  leading W P z A B m n (input P z w (W.entryTuple N ω))

omit [IsProbabilityMeasure μ] in
theorem leadingMeas {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (m n : ℕ) (hn : 0 < N) :
    Measurable (leadingAt W P z w A B N m n) := by
  have he : leadingAt W P z w A B N m n = fun ω =>
      Yobs W P N z w A B ω * powers m n (Yobs W P N z w A B ω) -
      linearPart W (tests P z w A B m n) (W.entryTuple N ω) := by
    funext ω
    rw [leadingIdentity W P z w A B hp hz hw m n hn ω,add_sub_cancel_left]
    rfl
  rw [he]
  have hm := observableMeasurable (N:=N) W P hp hz hw A B
  exact (hm.mul ((hm.pow_const m).mul ((continuous_star.measurable.comp hm).pow_const n))).sub
    ((linearMeas W (genuineTests P z w hp hz hw A B m n)).comp (W.measurable_entryTuple N))

#print axioms integralLinear
end PolynomialWigner.Paper45
