import PolynomialWigner.ActualProjectedErrorBounds
import PolynomialWigner.Overlaps

/-! Finite regular coordinates control every internal output pairing. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

@[simp] theorem trace_distinguished_mul {d : ℕ} (A : InternalMatrix d) :
    Matrix.trace (distinguished d * A) = A 0 0 := by
  have he : distinguished d = Matrix.stdBasisMatrix 0 0 (1 : ℂ) := by
    ext i j
    simp [distinguished,Matrix.stdBasisMatrix,eq_comm]
  rw [he]
  exact trace_coordinate_matrix A 0 0

/-- The only output coordinate absent from the regular pairings is the
actual distinguished pairing. This estimate applies to every internal matrix. -/
theorem norm_internalMatrix_le_regular_coordinates {d : ℕ} (P A : InternalMatrix d)
    (Z T : ℝ) (hZ : 0 ≤ Z) (hT : 0 ≤ T)
    (hreg : ∀ i j, ‖Matrix.trace (regularCoordinate P 0 i j * A)‖ ≤ Z)
    (hJ : ‖Matrix.trace (distinguished d*A)‖ ≤ T) :
    ‖A‖ ≤ (d+1 : ℕ)*(Z+(‖P‖/‖P 0 0‖)*T) := by
  rw [trace_distinguished_mul] at hJ
  have he (i j : Fin (d+1)) :
      A i j = Matrix.trace (regularCoordinate P 0 i j * A) + (P i j/P 0 0)*A 0 0 := by
    rw [regularCoordinate_pairing]
    ring
  have hb (i j : Fin (d+1)) : ‖A i j‖ ≤ Z+(‖P‖/‖P 0 0‖)*T := by
    rw [he]
    apply (norm_add_le _ _).trans
    apply add_le_add (hreg i j)
    rw [norm_mul,norm_div]
    exact mul_le_mul
      (div_le_div_of_nonneg_right (matrix_entry_le_opNorm P i j) (norm_nonneg _))
      hJ (norm_nonneg _) (div_nonneg (norm_nonneg _) (norm_nonneg _))
  apply matrix_opNorm_le_row_sum A _ (by positivity)
  intro i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb i j)

/-- Internal trace duality is bounded in the fixed dimension. -/
theorem norm_trace_internal_mul_le {d : ℕ} (B A : InternalMatrix d) :
    ‖Matrix.trace (B*A)‖ ≤ (d+1 : ℕ)*‖B‖*‖A‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (d+1), ‖B*A‖ := Finset.sum_le_sum
      (fun i _ => matrix_entry_le_opNorm (B*A) i i)
    _ = (d+1 : ℕ)*‖B*A‖ := by simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)

/-- The second estimate in (3.20) is uniform over arbitrary output matrices,
including output matrices depending on the same realization. -/
theorem norm_trace_le_regular_coordinates {d : ℕ} (P A B : InternalMatrix d)
    (Z T : ℝ) (hZ : 0 ≤ Z) (hT : 0 ≤ T)
    (hreg : ∀ i j, ‖Matrix.trace (regularCoordinate P 0 i j*A)‖ ≤ Z)
    (hJ : ‖Matrix.trace (distinguished d*A)‖ ≤ T) :
    ‖Matrix.trace (B*A)‖ ≤ ((d+1 : ℕ)^2 : ℝ)*‖B‖*(Z+(‖P‖/‖P 0 0‖)*T) := by
  apply (norm_trace_internal_mul_le B A).trans
  apply (mul_le_mul_of_nonneg_left (norm_internalMatrix_le_regular_coordinates P A Z T hZ hT hreg hJ)
    (by positivity : 0 ≤ (d+1 : ℕ)*‖B‖)).trans_eq
  ring

/-- A finite family of regular output coordinates defines one energy that
simultaneously controls every two-resolvent partial trace. -/
theorem family_internalMatrix_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (P : InternalMatrix d) (A : ι → InternalMatrix d) (T : ℝ) (hT : 0 ≤ T)
    (hJ : ∀ ν, ‖Matrix.trace (distinguished d*A ν)‖ ≤ T) :
    let Z := regularTraceSize (fun v : ι × (Fin (d+1) × Fin (d+1)) =>
      Matrix.trace (regularCoordinate P 0 v.2.1 v.2.2*A v.1))
    ∀ ν, ‖A ν‖ ≤ (d+1 : ℕ)*(Z+(‖P‖/‖P 0 0‖)*T) := by
  dsimp only
  intro ν
  apply norm_internalMatrix_le_regular_coordinates P (A ν) _ T
    (zero_le_one.trans (one_le_regularTraceSize _)) hT _ (hJ ν)
  intro i j
  exact norm_le_regularTraceSize
    (fun v : ι × (Fin (d+1) × Fin (d+1)) =>
      Matrix.trace (regularCoordinate P 0 v.2.1 v.2.2*A v.1)) (ν,(i,j))

end PolynomialWigner
