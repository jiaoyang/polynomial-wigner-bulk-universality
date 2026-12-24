import PolynomialWigner.ConditionalInverseSource
import PolynomialWigner.ActualFluctuationWordBounds

/-! All deterministic remainder estimates for fluctuation averaging follow
from the already proved sharp entrywise law. In particular, rank removal
requires no additional probabilistic estimate. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

theorem Pencil.schurDysonError_eq_inverse_difference (P : Pencil k d)
    (D : DysonData P) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) :
    P.schurDysonError z X i = (D.M z)⁻¹ - P.actualSchurComplement z X i -
      P.variance (P.resolventMean z X - D.M z) := by
  rw [D.dyson z hz]
  have hs := (varianceMap P.K).map_sub (P.resolventMean z X) (D.M z)
  change P.variance (P.resolventMean z X - D.M z) =
    P.variance (P.resolventMean z X) - P.variance (D.M z) at hs
  rw [hs]
  unfold Pencil.schurDysonError Pencil.actualSchurComplement
  abel

theorem Pencil.schurDysonError_bound_of_entrywise (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (Q v : ℝ) (hQ : 0 ≤ Q) (hv : 0 ≤ v)
    (hinv : ‖(D.M z)⁻¹‖ ≤ Q) (hclose : P.entrywiseDysonError D z X ≤ v)
    (hsmall : (d+1 : ℝ)^2 * v * Q ≤ 1/2) (i : Fin (N+1)) :
    ‖P.schurDysonError z X i‖ ≤ (2*(d+1 : ℝ)^2*Q^2+‖P.varianceCLM‖)*v := by
  have hsmall' : (d+1 : ℝ)^2*((2:ℝ)^(∅ : Finset (Fin (N+1))).card*v)*‖(D.M z)⁻¹‖ ≤ 1/2 := by
    simp only [Finset.card_empty,pow_zero,one_mul]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans hsmall
  have hA : ‖P.actualSchurComplement z X i‖ ≤ 2*Q := by
    rw [P.actualSchurComplement_eq_diagonal_inv hP z hz X hX]
    have hh := P.deletedInverseDiagonal_bound hP D z hz X hX v hv hclose ∅ hsmall' i (by simp)
    simpa only [Pencil.deletedInverseDiagonal,P.deletedResolvent_empty] using
      hh.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
  have hdiag : ‖P.physicalResolvent z X i i - D.M z‖ ≤ v := by
    simpa only [ite_true] using (P.entry_error_le D z X i i).trans hclose
  have hdiff := internalMatrix_inverse_difference_norm (P.actualSchurComplement z X i)
    (P.physicalResolvent z X i i) (D.M z) (D.M z)⁻¹
    (P.actualSchurComplement_mul_diagonal hP z hz X hX i)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz)))
  have hdiff' : ‖(D.M z)⁻¹ - P.actualSchurComplement z X i‖ ≤
      2*(d+1 : ℝ)^2*Q^2*v := by
    rw [norm_sub_rev]
    apply hdiff.trans
    calc
      _ ≤ (d+1 : ℝ)^2*(2*Q)*v*Q := by gcongr
      _ = _ := by ring
  rw [P.schurDysonError_eq_inverse_difference D z hz]
  apply (norm_sub_le _ _).trans
  calc
    _ ≤ 2*(d+1 : ℝ)^2*Q^2*v + ‖P.varianceCLM‖*v := by
      apply add_le_add hdiff'
      exact (P.varianceCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((P.mean_error_le_entrywise D z X).trans hclose) (norm_nonneg _))
    _ = _ := by ring

theorem Pencil.trace_removal_bound_of_entrywise (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (m Q v : ℝ) (hm : 0 ≤ m) (hQ : 0 ≤ Q) (hv : 0 ≤ v)
    (hM : ‖D.M z‖ ≤ m) (hinv : ‖(D.M z)⁻¹‖ ≤ Q)
    (hclose : P.entrywiseDysonError D z X ≤ v)
    (hsmall : (d+1 : ℝ)^2*v*Q ≤ 1/2) (i : Fin (N+1)) :
    ‖P.resolventMean z X - (((N+1 : ℕ) : ℂ)⁻¹) •
      (∑ j, P.physicalResolvent z (inputMinor X i) j j)‖ ≤
      (m+v)/(N+1 : ℝ) + 2*(d+1 : ℝ)^2*Q*v^2 := by
  have hsmall' : (d+1 : ℝ)^2*((2:ℝ)^(∅ : Finset (Fin (N+1))).card*v)*‖(D.M z)⁻¹‖ ≤ 1/2 := by
    simp only [Finset.card_empty,pow_zero,one_mul]
    exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans hsmall
  have hA : ‖P.actualSchurComplement z X i‖ ≤ 2*Q := by
    rw [P.actualSchurComplement_eq_diagonal_inv hP z hz X hX]
    have hh := P.deletedInverseDiagonal_bound hP D z hz X hX v hv hclose ∅ hsmall' i (by simp)
    simpa only [Pencil.deletedInverseDiagonal,P.deletedResolvent_empty] using
      hh.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
  have hdiag : ‖P.physicalResolvent z X i i‖ ≤ m+v := by
    have hh : ‖P.physicalResolvent z X i i-D.M z‖ ≤ v := by
      simpa only [ite_true] using (P.entry_error_le D z X i i).trans hclose
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hM hh)
  have hoff (j l : Fin (N+1)) (hjl : j ≠ l) : ‖P.physicalResolvent z X j l‖ ≤ v := by
    simpa only [hjl,ite_false,sub_zero] using (P.entry_error_le D z X j l).trans hclose
  have hterm (j : Fin N) :
      ‖P.physicalResolvent z X (i.succAbove j) i * P.actualSchurComplement z X i *
        P.physicalResolvent z X i (i.succAbove j)‖ ≤ 2*(d+1 : ℝ)^2*Q*v^2 := by
    apply (internalMatrix_norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans
    calc
      _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*v*(2*Q))*v := by
        gcongr
        · exact hoff _ _ (Fin.succAbove_ne i j)
        · exact hoff _ _ (Ne.symm (Fin.succAbove_ne i j))
      _ = _ := by ring
  rw [P.resolventMean_sub_minor_mean hP z hz X hX i,norm_smul,norm_inv,Complex.norm_natCast]
  have hn : (0 : ℝ) < N+1 := by positivity
  calc
    _ ≤ (((N+1 : ℕ) : ℝ)⁻¹) * ((m+v)+(N : ℝ)*(2*(d+1 : ℝ)^2*Q*v^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_add_le _ _).trans
      apply add_le_add hdiag
      apply (norm_sum_le _ _).trans
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => hterm j)
    _ = (m+v)/(N+1 : ℝ) + ((N : ℝ)/(N+1))*(2*(d+1 : ℝ)^2*Q*v^2) := by
      push_cast
      ring
    _ ≤ _ := by
      apply add_le_add_left
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hn).mpr (by linarith))

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A fluctuation-averaging bound and sharp entrywise closeness suffice for
the optimal averaged estimate. Every Schur error and trace-removal bound is
discharged in this theorem. -/
theorem actual_averaged_error_of_entrywise_and_centered_source (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (z : ℂ) (hz : z.im ≠ 0) (ω : Ω)
    (C m Q a v : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hvone : v ≤ 1)
    (hlower : 1/(N+1 : ℝ) ≤ v^2)
    (hM : ‖D.M z‖ ≤ m) (hinv : ‖(D.M z)⁻¹‖ ≤ Q)
    (hStable : StableWithBound (P.stability (D.M z) (D.M z)) C)
    (hclose : P.entrywiseDysonError D z (fun r => W.X (N+1) r ω) ≤ v)
    (hsmall : (d+1 : ℝ)^2*v*Q ≤ 1/2)
    (hstableSmall : (C*(d+1 : ℝ)^2*m*‖P.varianceCLM‖)*v ≤ 1/2)
    (hcenter : ‖blockVectorMean
      (fun i : Fin (N+1) => W.centeredSchurInverse P z i ω)‖ ≤ a) :
    ‖P.resolventMean z (fun r => W.X (N+1) r ω) - D.M z‖ ≤
      (2*C*(d+1 : ℝ)^2*m*
        (m+‖P.varianceCLM‖*(m+1+2*(d+1 : ℝ)^2*Q)*m+
          (2*(d+1 : ℝ)^2*Q^2+‖P.varianceCLM‖)))*(a+v^2) := by
  let T := m+1+2*(d+1 : ℝ)^2*Q
  let B := 2*(d+1 : ℝ)^2*Q^2+‖P.varianceCLM‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htrace (i : Fin (N+1)) :
      ‖W.minorResolventMean P z i ω - P.resolventMean z (fun r => W.X (N+1) r ω)‖ ≤ T*v^2 := by
    rw [norm_sub_rev]
    apply (P.trace_removal_bound_of_entrywise hP D z hz _
      (fun r => W.hermitian (N+1) r ω) m Q v hm hQ hv hM hinv hclose hsmall i).trans
    calc
      _ ≤ (m+1)*v^2+2*(d+1 : ℝ)^2*Q*v^2 := by
        apply add_le_add_right
        rw [div_eq_mul_inv]
        apply mul_le_mul (by linarith : m+v ≤ m+1)
          (by simpa only [one_div] using hlower) (by positivity) (by positivity)
      _ = T*v^2 := by dsimp [T]; ring
  have hsource (i : Fin (N+1)) :
      ‖P.schurDysonError z (fun r => W.X (N+1) r ω) i‖ ≤ B*v :=
    P.schurDysonError_bound_of_entrywise hP D z hz _ (fun r => W.hermitian (N+1) r ω)
      Q v hQ hv hinv hclose hsmall i
  have hdiag (i : Fin (N+1)) :
      ‖P.physicalResolvent z (fun r => W.X (N+1) r ω) i i-D.M z‖ ≤ v := by
    simpa only [ite_true] using (P.entry_error_le D z _ i i).trans hclose
  have hmean := (P.mean_error_le_entrywise D z (fun r => W.X (N+1) r ω)).trans hclose
  have hstable : (C*(d+1 : ℝ)^2*‖D.M z‖*‖P.varianceCLM‖)*
      ‖P.resolventMean z (fun r => W.X (N+1) r ω)-D.M z‖ ≤ 1/2 := by
    apply le_trans _ hstableSmall
    gcongr
  have hclosed := W.actual_resolventMean_averaged_source_bound P hP D z hz ω
    C a (T*v^2) (B*v) v hC ha (by positivity) (by positivity) hv
    hStable hcenter htrace hsource hdiag hstable
  apply hclosed.trans
  calc
    _ ≤ 2*C*(d+1 : ℝ)^2*m*((a+‖P.varianceCLM‖*(T*v^2))*m+(B*v)*v) := by gcongr
    _ = (2*C*(d+1 : ℝ)^2*m)*(m*a+(‖P.varianceCLM‖*T*m+B)*v^2) := by ring
    _ ≤ (2*C*(d+1 : ℝ)^2*m)*(m+(‖P.varianceCLM‖*T*m+B))*(a+v^2) := by
      conv_rhs => rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hK : 0 ≤ ‖P.varianceCLM‖*T*m+B := by positivity
      nlinarith [mul_nonneg hm (sq_nonneg v),mul_nonneg hK ha]
    _ = _ := by dsimp [T,B]; ring

end WignerInput
end PolynomialWigner
