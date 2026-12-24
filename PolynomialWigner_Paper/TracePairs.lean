import PolynomialWigner.ScalarDysonIdentity
import PolynomialWigner.CoefficientCutScales

noncomputable section
open Matrix
namespace PolynomialWigner.Paper45
variable {k d N : ℕ}
set_option maxHeartbeats 900000

def ordered (P : Pencil k d) (r : Fin k) (i j : Fin N) :=
  stdBasisMatrix i j (P.K r)

def ntr (A : Matrix (Fin N) (Fin N) (InternalMatrix d)) :=
  trace (physicalBlockMean (N:ℂ)⁻¹ A)

theorem orderedTrace (P : Pencil k d) (r : Fin k) (i j : Fin N)
    (A : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    ntr (ordered P r i j * A) = (N:ℂ)⁻¹ * trace (P.K r * A j i) := by
  rw [ntr,physicalBlockMean,trace_smul,ordered,trace_coordinate_mul,smul_eq_mul]

theorem blockHS_eq (A : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    blockHilbertSchmidt (physicalBlocks A) = rectangularHS A := by
  have hs (B : InternalMatrix d) : matrixHilbertSchmidt B ^ 2 = entryEnergy B := rectangularHS_sq B
  simp only [blockHilbertSchmidt,hs,physicalBlocks_entryEnergy,rectangularHS]

def pairing (K : InternalMatrix d) (A B : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (rev : Bool) : ℂ :=
  ∑ i, ∑ j, trace (K * A j i) * trace (K * if rev then B i j else B j i)

theorem pairingBound (K : InternalMatrix d) (A B : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (rev : Bool) :
    ‖pairing K A B rev‖ ≤ (matrixHilbertSchmidt K)^2 *
      (blockHilbertSchmidt A * blockHilbertSchmidt B) := by
  let f := physicalTraceMatrix (Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ) K (n:=Fin N)
  let T := if rev then f B else (f B)ᵀ
  have ht : matrixHilbertSchmidt T = matrixHilbertSchmidt (f B) := by
    unfold T
    split <;> simp [matrixHilbertSchmidt_transpose]
  have h := norm_weighted_entry_sum_le (f A)ᵀ T (of fun _ _ => 1) 1 zero_le_one (by simp)
  simp only [of_apply,one_mul,matrixHilbertSchmidt_transpose,ht] at h
  have he : pairing K A B rev = ∑ i, ∑ j, (f A)ᵀ i j * T i j := by
    cases rev <;> rfl
  rw [he]
  apply h.trans
  apply (mul_le_mul (physicalTraceMatrix_hilbertSchmidt_le K A)
    (physicalTraceMatrix_hilbertSchmidt_le K B) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq
  ring

theorem orderedTracePair (P : Pencil k d)
    (A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) (rev : Bool) :
    let s := (N:ℂ)⁻¹ * ∑ r, ∑ i, ∑ j,
      ntr (ordered P r i j * A) * ntr ((if rev then ordered P r j i else ordered P r i j)*B)
    s = 1 / (N:ℂ)^3 * ∑ r, pairing (P.K r) A B rev ∧
    ‖s‖ ≤ ((∑ r, (matrixHilbertSchmidt (P.K r))^2) / (N:ℝ)^3) *
      (blockHilbertSchmidt A * blockHilbertSchmidt B) := by
  dsimp only
  refine and_iff_left_of_imp ?_ |>.mpr ?_
  · intro h
    rw [h]
    exact normalized_covariance_sum_bound N _ _ _ _ (fun r => pairingBound (P.K r) A B rev)
  · cases rev <;> simp only [Bool.false_eq_true,if_false,if_true,orderedTrace,pairing,Finset.mul_sum]
    all_goals
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      simp only [one_div, ← inv_pow]
      ring

end PolynomialWigner.Paper45
