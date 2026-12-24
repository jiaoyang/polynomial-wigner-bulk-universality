import PolynomialWigner.TwoResolventBounds
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Dimension-independent Hilbert--Schmidt product estimates

The physical dimension must not enter the constant when bounded Schur lifts
are multiplied onto a scalar resolvent. These estimates use the Euclidean
operator bound, rather than an entrywise bound with a dimension loss.
-/

noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

def entryEnergy (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
def rectangularHS (A : Matrix m n ℂ) : ℝ := Real.sqrt (entryEnergy A)

theorem entryEnergy_nonneg (A : Matrix m n ℂ) : 0 ≤ entryEnergy A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rectangularHS_nonneg (A : Matrix m n ℂ) : 0 ≤ rectangularHS A :=
  Real.sqrt_nonneg _

theorem rectangularHS_sq (A : Matrix m n ℂ) : rectangularHS A ^ 2 = entryEnergy A :=
  Real.sq_sqrt (entryEnergy_nonneg A)

section Frobenius
attribute [local instance] Matrix.frobeniusNormedAddCommGroup

theorem rectangularHS_eq_frobenius (A : Matrix m n ℂ) : rectangularHS A = ‖A‖ := by
  simp [rectangularHS, entryEnergy, Matrix.frobenius_norm_def,
    Real.sqrt_eq_rpow, Real.rpow_two]

theorem rectangularHS_add_le (A B : Matrix m n ℂ) :
    rectangularHS (A + B) ≤ rectangularHS A + rectangularHS B := by
  simp only [rectangularHS_eq_frobenius]
  exact norm_add_le A B

end Frobenius

theorem entryEnergy_conjTranspose (A : Matrix m n ℂ) :
    entryEnergy A.conjTranspose = entryEnergy A := by
  unfold entryEnergy
  simp only [Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

theorem rectangularHS_conjTranspose (A : Matrix m n ℂ) :
    rectangularHS A.conjTranspose = rectangularHS A := by
  rw [rectangularHS, entryEnergy_conjTranspose]
  rfl

/-- An operator bound on Euclidean vectors, written without selecting any
matrix norm instance. -/
def L2ActionBound (A : Matrix m n ℂ) (C : ℝ) : Prop :=
  ∀ x : n → ℂ, (∑ i, ‖A.mulVec x i‖ ^ 2) ≤ C ^ 2 * ∑ j, ‖x j‖ ^ 2

/-- Left multiplication costs the operator bound and no dimension factor. -/
theorem entryEnergy_mul_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) {C : ℝ}
    (hA : L2ActionBound A C) : entryEnergy (A * B) ≤ C ^ 2 * entryEnergy B := by
  unfold entryEnergy
  calc
    (∑ i, ∑ j, ‖(A * B) i j‖ ^ 2) = ∑ j, ∑ i, ‖(A * B) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, C ^ 2 * ∑ i, ‖B i j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hA (fun i => B i j)
    _ = C ^ 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]

theorem rectangularHS_mul_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hA : L2ActionBound A C) :
    rectangularHS (A * B) ≤ C * rectangularHS B := by
  have h := entryEnergy_mul_le A B hA
  rw [← rectangularHS_sq, ← rectangularHS_sq] at h
  apply (sq_le_sq₀ (rectangularHS_nonneg (A * B))
    (mul_nonneg hC (rectangularHS_nonneg B))).mp
  simpa only [mul_pow] using h

/-- Right multiplication follows by adjoints and the same column estimate. -/
theorem rectangularHS_mul_right_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hB : L2ActionBound B.conjTranspose C) :
    rectangularHS (A * B) ≤ rectangularHS A * C := by
  rw [← rectangularHS_conjTranspose (A * B), Matrix.conjTranspose_mul]
  exact (rectangularHS_mul_le B.conjTranspose A.conjTranspose hC hB).trans_eq
    (by rw [rectangularHS_conjTranspose, mul_comm])

theorem rectangularHS_sandwich_le (V : Matrix l m ℂ) (A : Matrix m m ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hV : L2ActionBound V C) :
    rectangularHS (V * A * V.conjTranspose) ≤ C ^ 2 * rectangularHS A := by
  have h := rectangularHS_mul_right_le (V * A) V.conjTranspose hC
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hV)
  exact h.trans (by
    calc rectangularHS (V * A) * C ≤ (C * rectangularHS A) * C :=
          mul_le_mul_of_nonneg_right (rectangularHS_mul_le V A hC hV) hC
         _ = C ^ 2 * rectangularHS A := by ring)

section OperatorNorm
open scoped Matrix.L2OpNorm
variable [DecidableEq n]

/-- The concrete Euclidean operator norm supplies `L2ActionBound`. -/
theorem l2ActionBound_opNorm (A : Matrix m n ℂ) : L2ActionBound A ‖A‖ := by
  intro x
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv n ℂ).symm x)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, WithLp.equiv_symm_pi_apply] using hsq

end OperatorNorm

section SchurExpansion

/-- The four terms in the Schur expansion of a two-resolvent observable. -/
theorem schur_two_resolvent_expansion (D B : Matrix n n ℂ)
    (V : Matrix n m ℂ) (gs gt : Matrix m m ℂ) :
    (D + V * gs * V.conjTranspose) * B * (D + V * gt * V.conjTranspose) =
      D * B * D + V * gs * V.conjTranspose * B * D +
        D * B * (V * gt * V.conjTranspose) +
        V * (gs * (V.conjTranspose * B * V) * gt) * V.conjTranspose := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- The first estimate in (3.14), before substituting the one-resolvent and
positive-trace bounds. Every coefficient depends only on bounds for the
background, lift and observable; none depends on physical dimension. -/
theorem schur_two_resolvent_hs_bound (D B : Matrix n n ℂ)
    (V : Matrix n m ℂ) (gs gt : Matrix m m ℂ) {d b v : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hD : L2ActionBound D d) (hDstar : L2ActionBound D.conjTranspose d)
    (hB : L2ActionBound B b) (hBstar : L2ActionBound B.conjTranspose b)
    (hV : L2ActionBound V v) :
    rectangularHS ((D + V * gs * V.conjTranspose) * B *
      (D + V * gt * V.conjTranspose)) ≤
      d * b * rectangularHS D + v ^ 2 * b * d *
        (rectangularHS gs + rectangularHS gt) +
      v ^ 2 * rectangularHS (gs * (V.conjTranspose * B * V) * gt) := by
  have h₀ : rectangularHS (D * B * D) ≤ d * b * rectangularHS D := by
    rw [Matrix.mul_assoc]
    calc
      rectangularHS (D * (B * D)) ≤ d * rectangularHS (B * D) :=
        rectangularHS_mul_le D (B * D) hd hD
      _ ≤ d * (b * rectangularHS D) :=
        mul_le_mul_of_nonneg_left (rectangularHS_mul_le B D hb hB) hd
      _ = _ := by ring
  have h₁ : rectangularHS (V * gs * V.conjTranspose * B * D) ≤
      v ^ 2 * b * d * rectangularHS gs := by
    calc
      rectangularHS (V * gs * V.conjTranspose * B * D) ≤
          rectangularHS (V * gs * V.conjTranspose * B) * d :=
        rectangularHS_mul_right_le _ D hd hDstar
      _ ≤ (rectangularHS (V * gs * V.conjTranspose) * b) * d :=
        mul_le_mul_of_nonneg_right (rectangularHS_mul_right_le _ B hb hBstar) hd
      _ ≤ ((v ^ 2 * rectangularHS gs) * b) * d := by
        gcongr
        exact rectangularHS_sandwich_le V gs hv hV
      _ = _ := by ring
  have h₂ : rectangularHS (D * B * (V * gt * V.conjTranspose)) ≤
      v ^ 2 * b * d * rectangularHS gt := by
    rw [Matrix.mul_assoc D B]
    calc
      rectangularHS (D * (B * (V * gt * V.conjTranspose))) ≤
          d * rectangularHS (B * (V * gt * V.conjTranspose)) :=
        rectangularHS_mul_le _ _ hd hD
      _ ≤ d * (b * rectangularHS (V * gt * V.conjTranspose)) :=
        mul_le_mul_of_nonneg_left (rectangularHS_mul_le _ _ hb hB) hd
      _ ≤ d * (b * (v ^ 2 * rectangularHS gt)) := by
        gcongr
        exact rectangularHS_sandwich_le V gt hv hV
      _ = _ := by ring
  have h₃ := rectangularHS_sandwich_le V (gs * (V.conjTranspose * B * V) * gt) hv hV
  rw [schur_two_resolvent_expansion]
  apply (rectangularHS_add_le _ _).trans
  apply (add_le_add_right (rectangularHS_add_le _ _) _).trans
  apply (add_le_add_right (add_le_add_right (rectangularHS_add_le _ _) _) _).trans
  nlinarith

end SchurExpansion
end PolynomialWigner
