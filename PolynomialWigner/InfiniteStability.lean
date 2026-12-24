import PolynomialWigner.Nilpotent
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Data.Matrix.Block
import Mathlib.Data.List.Induction

/-!
# The finite-dimensional stability calculation at infinity

This file proves the block joint-nilpotency step (2.23) and the exact determinant
identity in (2.25). It does not assert algebraicity or analyticity of the physical
Dyson solution, which are separate analytic inputs to Proposition 2.5.
-/

noncomputable section
open scoped BigOperators Matrix
open Matrix Polynomial

namespace PolynomialWigner

section Determinant

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A nilpotent complex matrix has characteristic polynomial `X ^ dimension`. -/
theorem nilpotent_matrix_charpoly (T : Matrix n n ℂ) (hT : IsNilpotent T) :
    T.charpoly = Polynomial.X ^ Fintype.card n := by
  apply sub_eq_zero.mp
  exact (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hT).eq_zero

/-- Equation (2.25): the determinant is exactly one, not merely nonzero. -/
theorem nilpotent_matrix_det_one_sub (T : Matrix n n ℂ) (hT : IsNilpotent T) :
    Matrix.det (1 - T) = 1 := by
  have he := congrArg (Polynomial.eval 1) (nilpotent_matrix_charpoly T hT)
  simpa [Matrix.charpoly, Matrix.eval_det, Matrix.matPolyEquiv_charmatrix] using he

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Basis-independent determinant identity for a nilpotent endomorphism. -/
theorem nilpotent_end_det_one_sub (T : Module.End ℂ V) (hT : IsNilpotent T) :
    LinearMap.det (1 - T) = 1 := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  have hN := hT.map (LinearMap.toMatrixAlgEquiv b)
  have hd := nilpotent_matrix_det_one_sub ((LinearMap.toMatrixAlgEquiv b) T) hN
  rw [← LinearMap.det_toMatrix b]
  simpa only [map_sub, LinearMap.toMatrix_one, LinearMap.toMatrixAlgEquiv_apply] using hd

end Determinant

section LowerBlock

variable {top bot ι : Type*} [Fintype top] [Fintype bot]
  [DecidableEq top] [DecidableEq bot] [Fintype ι]

/-- The form of `M∞ Kᵣ` in (2.23). -/
def lowerBlock (B : Matrix bot top ℂ) (D : Matrix bot bot ℂ) :
    Matrix (top ⊕ bot) (top ⊕ bot) ℂ := Matrix.fromBlocks 0 0 B D

omit [Fintype ι] in
/-- The product formula isolates the bottom-right word before the last letter.
It remains correct for an empty prefix, which is important for exponent one. -/
theorem lowerBlock_word_append (B : ι → Matrix bot top ℂ) (D : ι → Matrix bot bot ℂ)
    (w : List ι) (j : ι) :
    wordProduct (fun i => lowerBlock (B i) (D i)) (w ++ [j]) =
      lowerBlock (wordProduct D w * B j) (wordProduct D w * D j) := by
  induction w with
  | nil => simp [wordProduct, lowerBlock]
  | cons i w ih =>
      change lowerBlock (B i) (D i) *
        wordProduct (fun i => lowerBlock (B i) (D i)) (w ++ [j]) = _
      rw [ih]
      simp only [lowerBlock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, mul_zero, zero_mul,
        add_zero, zero_add, wordProduct, List.map_cons, List.prod_cons, Matrix.mul_assoc, mul_assoc]

omit [Fintype ι] in
/-- Joint nilpotency of the bottom-right tuple with exponent `ν` gives joint
nilpotency of the full lower blocks with exponent `ν+1`, exactly as in (2.23). -/
theorem lowerBlock_jointlyNilpotent (B : ι → Matrix bot top ℂ)
    (D : ι → Matrix bot bot ℂ) (ν : ℕ) (hD : JointlyNilpotentAt D ν) :
    JointlyNilpotentAt (fun i => lowerBlock (B i) (D i)) (ν + 1) := by
  intro w hw
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w j ih =>
      have hw' : w.length = ν := by simpa using hw
      rw [lowerBlock_word_append, hD w hw']
      simp [lowerBlock]

omit [DecidableEq top] [DecidableEq bot] in
/-- Direct verification of the block multiplication displayed in (2.23). -/
theorem infinity_coefficient_product (Q : Matrix bot bot ℂ)
    (a : Matrix top top ℂ) (c : Matrix top bot ℂ)
    (b : Matrix bot top ℂ) (D : Matrix bot bot ℂ) :
    Matrix.fromBlocks (0 : Matrix top top ℂ) 0 0 Q * Matrix.fromBlocks a c b D =
      lowerBlock (Q * b) (Q * D) := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, lowerBlock]

/-- The limiting Kraus endomorphism, indexed by the actual block direct sum. -/
def lowerBlockKrausEnd (B : ι → Matrix bot top ℂ) (D : ι → Matrix bot bot ℂ) :
    Module.End ℂ (Matrix (top ⊕ bot) (top ⊕ bot) ℂ) where
  toFun := krausMap (fun i => lowerBlock (B i) (D i))
  map_add' := by
    intro X Y
    simp only [krausMap, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    simp only [krausMap, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- Equation (2.24) follows from the bottom-right tuple's nilpotency. -/
theorem lowerBlockKrausEnd_pow_eq_zero (B : ι → Matrix bot top ℂ)
    (D : ι → Matrix bot bot ℂ) (ν : ℕ) (hD : JointlyNilpotentAt D ν) :
    lowerBlockKrausEnd B D ^ (ν + 1) = 0 := by
  apply LinearMap.ext
  intro X
  rw [Module.End.pow_apply]
  exact kraus_iterate_eq_zero_of_jointlyNilpotentAt _ _
    (lowerBlock_jointlyNilpotent B D ν hD) X

/-- Equations (2.23)--(2.25) together: the lower-right joint nilpotency suffices
for determinant one and the explicit inverse of the full stability map. -/
theorem lowerBlock_stability_det_and_inverse (B : ι → Matrix bot top ℂ)
    (D : ι → Matrix bot bot ℂ) (ν : ℕ) (hD : JointlyNilpotentAt D ν) :
    LinearMap.det (1 - lowerBlockKrausEnd B D) = 1 ∧
    (1 - lowerBlockKrausEnd B D) * finiteGeometricSum (lowerBlockKrausEnd B D) (ν + 1) = 1 ∧
    finiteGeometricSum (lowerBlockKrausEnd B D) (ν + 1) * (1 - lowerBlockKrausEnd B D) = 1 := by
  have hNil := lowerBlockKrausEnd_pow_eq_zero B D ν hD
  exact ⟨nilpotent_end_det_one_sub _ ⟨ν + 1, hNil⟩,
    nilpotent_stability_inverse _ _ hNil⟩

end LowerBlock

section MatrixKraus

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The missing determinant conclusion accompanying the already proved finite
geometric inverse of the limiting Kraus stability map. -/
theorem matrixKraus_stability_det
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hA : JointlyNilpotentAt A n) :
    LinearMap.det (1 - matrixKrausEnd A) = 1 :=
  nilpotent_end_det_one_sub _ ⟨n, matrixKrausEnd_pow_eq_zero A n hA⟩

/-- Both exact conclusions of (2.25), with the finite inverse exhibited. -/
theorem matrixKraus_stability_det_and_inverse
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hA : JointlyNilpotentAt A n) :
    LinearMap.det (1 - matrixKrausEnd A) = 1 ∧
    (1 - matrixKrausEnd A) * finiteGeometricSum (matrixKrausEnd A) n = 1 ∧
    finiteGeometricSum (matrixKrausEnd A) n * (1 - matrixKrausEnd A) = 1 :=
  ⟨matrixKraus_stability_det A n hA, matrixKraus_stability_inverse A n hA⟩

end MatrixKraus

end PolynomialWigner
