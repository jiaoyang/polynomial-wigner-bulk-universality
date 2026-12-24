import PolynomialWigner.DysonBootstrap

/-! Exact full/minor comparison identities over the internal matrix ring.
These identify the trace-removal term in the approximate Dyson equation. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
section BlockRing
variable {R m n : Type*} [Ring R] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The lower-right full inverse differs from the minor inverse by the
product of its off-diagonal blocks and the diagonal Schur complement. -/
theorem inverse_lower_right_sub_minor (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R)
    (hLG : Matrix.fromBlocks A B C D * G = 1)
    (hGL : G * Matrix.fromBlocks A B C D = 1) (hQD : Q*D=1) (hDQ : D*Q=1) :
    G.toBlocks₂₂ - Q = G.toBlocks₂₁ * (A-B*Q*C) * G.toBlocks₁₂ := by
  have h := congrArg Matrix.toBlocks₂₂ hLG
  rw [← Matrix.fromBlocks_toBlocks G,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one] at h
  simp only [Matrix.toBlocks_fromBlocks₂₂] at h
  have hh := congrArg (fun T => Q*T) h
  dsimp only at hh
  rw [mul_add,← mul_assoc Q D,hQD,one_mul,mul_one] at hh
  have hG := inverse_block_mul_schur_complement A B C D Q G hGL hDQ
  calc
    _ = -(Q*C*G.toBlocks₁₂) := by
      rw [← Matrix.mul_assoc] at hh
      have hz := congrArg (fun T => T-Q-Q*C*G.toBlocks₁₂) hh
      convert hz using 1 <;> abel
    _ = -(Q*C*(G.toBlocks₁₁*(A-B*Q*C))*G.toBlocks₁₂) := by rw [hG,Matrix.mul_one]
    _ = _ := by
      rw [inverse_lower_block_eq A B C D Q G hLG hQD]
      simp only [Matrix.neg_mul,Matrix.mul_assoc]
end BlockRing

section PhysicalRing
variable {R : Type*} [Ring R] {N : ℕ}

/-- Exact entrywise removal of a physical block. -/
theorem physical_minor_resolvent_difference
    (A G : Matrix (Fin (N+1)) (Fin (N+1)) R) (Q : Matrix (Fin N) (Fin N) R)
    (i : Fin (N+1)) (hAG : A*G=1) (hGA : G*A=1)
    (hQA : Q*physicalMinor A i=1) (hAQ : physicalMinor A i*Q=1)
    (j l : Fin N) :
    G (i.succAbove j) (i.succAbove l) - Q j l =
      G (i.succAbove j) i * (A i i - minorQuadraticForm A Q i) * G i (i.succAbove l) := by
  let e := splitPhysicalIndex i
  let a : Matrix Unit Unit R := fun _ _ => A i i
  let b : Matrix Unit (Fin N) R := fun _ j => A i (i.succAbove j)
  let c : Matrix (Fin N) Unit R := fun j _ => A (i.succAbove j) i
  have hsplit : Matrix.fromBlocks a b c (physicalMinor A i) = A.submatrix e e := by
    ext x y
    cases x <;> cases y <;> rfl
  have hleft : Matrix.fromBlocks a b c (physicalMinor A i) * G.submatrix e e = 1 := by
    rw [hsplit,Matrix.submatrix_mul_equiv A G e e e,hAG,Matrix.submatrix_one_equiv]
  have hright : G.submatrix e e * Matrix.fromBlocks a b c (physicalMinor A i) = 1 := by
    rw [hsplit,Matrix.submatrix_mul_equiv G A e e e,hGA,Matrix.submatrix_one_equiv]
  have h := congrArg (fun T : Matrix (Fin N) (Fin N) R => T j l)
    (inverse_lower_right_sub_minor a b c (physicalMinor A i) Q (G.submatrix e e)
      hleft hright hQA hAQ)
  simp [a,b,c,e,Matrix.toBlocks₂₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₂,
    Matrix.mul_apply,Matrix.submatrix_apply,Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  exact h
end PhysicalRing

variable {k d N : ℕ}

/-- The true physical Schur complement of the polynomial pencil. -/
def Pencil.actualSchurComplement (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) : InternalMatrix d :=
  L.constant z - L.physicalRandomPart X i i - L.minorSelfEnergy z X i

/-- The actual generalized full and minor resolvents satisfy the block
rank-removal identity, with no inverse or rank assumptions left over. -/
theorem Pencil.actual_minor_resolvent_difference (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (N+1)) (j l : Fin N) :
    L.physicalResolvent z X (i.succAbove j) (i.succAbove l) -
      L.physicalResolvent z (inputMinor X i) j l =
      L.physicalResolvent z X (i.succAbove j) i * L.actualSchurComplement z X i *
        L.physicalResolvent z X i (i.succAbove l) := by
  have hA : IsUnit (L.evaluate z X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hL _ X z hX hz).1)
  have hQ : IsUnit (L.evaluate z (inputMinor X i)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hL _ _ z (inputMinor_hermitian X i hX) hz).1)
  have hQA := L.physicalBlock_resolvent_identity_right z (inputMinor X i) hQ
  have hAQ := L.physicalBlock_resolvent_identity z (inputMinor X i) hQ
  rw [← L.physicalMinor_evaluate z X i] at hQA hAQ
  have h := physical_minor_resolvent_difference
    (physicalLift (L.constant z) - L.physicalRandomPart X)
    (L.physicalResolvent z X) (L.physicalResolvent z (inputMinor X i)) i
    (L.physicalBlock_resolvent_identity z X hA) (L.physicalBlock_resolvent_identity_right z X hA)
    hQA hAQ j l
  rw [minorQuadraticForm_diagonal_sub] at h
  simpa only [Pencil.actualSchurComplement,Matrix.sub_apply,physicalLift,
    Matrix.diagonal_apply_eq] using h

/-- Exact difference of full and minor normalized physical traces. The minor
uses the same denominator as the full matrix. -/
theorem Pencil.resolventMean_sub_minor_mean (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (N+1)) :
    L.resolventMean z X - (((N+1 : ℕ) : ℂ)⁻¹) •
      (∑ j, L.physicalResolvent z (inputMinor X i) j j) =
      (((N+1 : ℕ) : ℂ)⁻¹) • (L.physicalResolvent z X i i +
        ∑ j, L.physicalResolvent z X (i.succAbove j) i * L.actualSchurComplement z X i *
          L.physicalResolvent z X i (i.succAbove j)) := by
  change (((N+1 : ℕ) : ℂ)⁻¹) • (∑ j, L.physicalResolvent z X j j) - _ = _
  rw [← smul_sub,Fin.sum_univ_succAbove _ i]
  congr 1
  calc
    _ = L.physicalResolvent z X i i + ∑ j,
        (L.physicalResolvent z X (i.succAbove j) (i.succAbove j) -
          L.physicalResolvent z (inputMinor X i) j j) := by rw [Finset.sum_sub_distrib]; abel
    _ = _ := by simp_rw [L.actual_minor_resolvent_difference hL z hz X hX]

section NormBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- A finite row/column Cauchy--Schwarz bound for the actual rank-removal
term, losing only the fixed internal dimension. -/
theorem internalMatrix_sum_sandwich_norm_le {n : Type*} [Fintype n]
    (A B : n → InternalMatrix d) (S : InternalMatrix d) :
    ‖∑ j, A j*S*B j‖ ≤ (d+1 : ℝ)^2 * ‖S‖ *
      Real.sqrt (∑ j, ‖A j‖^2) * Real.sqrt (∑ j, ‖B j‖^2) := by
  calc
    _ ≤ ∑ j, ‖A j*S*B j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ((d+1 : ℝ)^2 * ‖S‖) * (‖A j‖*‖B j‖) := by
      apply Finset.sum_le_sum
      intro j _
      apply (internalMatrix_norm_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans_eq
      ring
    _ = ((d+1 : ℝ)^2 * ‖S‖) * ∑ j, ‖A j‖*‖B j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((d+1 : ℝ)^2 * ‖S‖) *
        (Real.sqrt (∑ j, ‖A j‖^2) * Real.sqrt (∑ j, ‖B j‖^2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ = _ := by ring

/-- Actual normalized trace-removal bound from the row and column square
sums. Ward estimates can now be substituted directly. -/
theorem Pencil.resolventMean_sub_minor_mean_norm_le (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (N+1)) :
    ‖L.resolventMean z X - (((N+1 : ℕ) : ℂ)⁻¹) •
      (∑ j, L.physicalResolvent z (inputMinor X i) j j)‖ ≤
      (((N+1 : ℕ) : ℝ)⁻¹) * (‖L.physicalResolvent z X i i‖ +
        (d+1 : ℝ)^2 * ‖L.actualSchurComplement z X i‖ *
          Real.sqrt (∑ j, ‖L.physicalResolvent z X (i.succAbove j) i‖^2) *
          Real.sqrt (∑ j, ‖L.physicalResolvent z X i (i.succAbove j)‖^2)) := by
  rw [L.resolventMean_sub_minor_mean hL z hz X hX i,norm_smul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add_left (internalMatrix_sum_sandwich_norm_le _ _ _) _)

end NormBounds
end PolynomialWigner
