import PolynomialWigner.SchurBootstrapBounds

/-! Diagonal inverse and minor-diagonal bounds under the bootstrap's actual
entrywise closeness. These discharge the extra inverse and minor bounds in Ward estimates. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- A true left inverse remains bounded when its matrix is close to a fixed
invertible reference, in the entrywise internal norm. -/
theorem internalMatrix_leftInverse_norm_of_close (S G M Q : InternalMatrix d)
    (hSG : S*G=1) (hMQ : M*Q=1)
    (hsmall : (d+1 : ℝ)^2*‖G-M‖*‖Q‖≤1/2) : ‖S‖≤2*‖Q‖ := by
  have he : S=Q+S*(M-G)*Q := by
    calc
      _ = S*(M*Q) := by rw [hMQ,mul_one]
      _ = Q+(S*M*Q-(S*G)*Q) := by rw [hSG,one_mul]; noncomm_ring
      _ = Q+S*(M-G)*Q := by noncomm_ring
  have hbound : ‖S‖≤‖Q‖+‖S‖*((d+1 : ℝ)^2*‖G-M‖*‖Q‖) := by
    conv_lhs => rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (internalMatrix_norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans_eq
    rw [norm_sub_rev]
    ring
  have h := mul_le_mul_of_nonneg_left hsmall (norm_nonneg S)
  nlinarith

/-- Actual Schur inverses are bounded by closeness of the diagonal resolvent
block to its physical Dyson value; no inverse bound is postulated separately. -/
theorem Pencil.actualSchurComplement_norm_of_diagonal_close (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r) (i : Fin (N+1))
    (hsmall : (d+1 : ℝ)^2*‖P.physicalResolvent z X i i-D.M z‖*‖(D.M z)⁻¹‖≤1/2) :
    ‖P.actualSchurComplement z X i‖≤2*‖(D.M z)⁻¹‖ := by
  exact internalMatrix_leftInverse_norm_of_close _ _ (D.M z) (D.M z)⁻¹
    (P.actual_minor_schur_equation hP z hz X hX i)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))) hsmall

/-- A true minor diagonal is bounded by full diagonal closeness and small
full off-diagonal blocks. This closes the minor Ward-bound input. -/
theorem Pencil.minor_diagonal_bound_of_full_close (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose=X r)
    (δ : ℝ) (hδ : 0≤δ)
    (hdiag : ∀ i, ‖P.physicalResolvent z X i i-D.M z‖≤δ)
    (hoff : ∀ i j, i≠j → ‖P.physicalResolvent z X i j‖≤δ)
    (hsmall : (d+1 : ℝ)^2*δ*‖(D.M z)⁻¹‖≤1/2)
    (i : Fin (N+1)) (j : Fin N) :
    ‖P.physicalResolvent z (inputMinor X i) j j‖≤
      ‖D.M z‖+δ+2*(d+1 : ℝ)^2*‖(D.M z)⁻¹‖*δ^2 := by
  have hS : ‖P.actualSchurComplement z X i‖≤2*‖(D.M z)⁻¹‖ :=
    P.actualSchurComplement_norm_of_diagonal_close hP D z hz X hX i
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _))
        (norm_nonneg _)).trans hsmall)
  have hG : ‖P.physicalResolvent z X (i.succAbove j) (i.succAbove j)‖≤‖D.M z‖+δ := by
    calc
      _ = ‖(P.physicalResolvent z X (i.succAbove j) (i.succAbove j)-D.M z)+D.M z‖ := by congr 1; abel
      _ ≤ ‖P.physicalResolvent z X (i.succAbove j) (i.succAbove j)-D.M z‖+‖D.M z‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hdiag (i.succAbove j)]
  have hleft := hoff (i.succAbove j) i (Fin.succAbove_ne i j)
  have hright := hoff i (i.succAbove j) (Ne.symm (Fin.succAbove_ne i j))
  have hdiff := P.actual_minor_resolvent_difference hP z hz X hX i j j
  have he : P.physicalResolvent z (inputMinor X i) j j =
      P.physicalResolvent z X (i.succAbove j) (i.succAbove j)-
        P.physicalResolvent z X (i.succAbove j) i*P.actualSchurComplement z X i*
          P.physicalResolvent z X i (i.succAbove j) := by
    rw [← hdiff]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add hG
  calc
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*‖P.physicalResolvent z X (i.succAbove j) i‖*
      ‖P.actualSchurComplement z X i‖)*‖P.physicalResolvent z X i (i.succAbove j)‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1 : ℝ)*((d+1 : ℝ)*δ*(2*‖(D.M z)⁻¹‖))*δ := by gcongr
    _ = _ := by ring

end PolynomialWigner
