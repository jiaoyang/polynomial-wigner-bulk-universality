import PolynomialWigner_Paper.Level
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Composition

/-! Schur elimination and auxiliary determinants over a commutative domain. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Polynomial
set_option maxHeartbeats 1500000
variable {R : Type*} [CommRing R] {ι κ ν n : Type*}

def flatDet [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : Matrix ι ι (Matrix n n R)) : R := (Matrix.compRingEquiv ι n R A).det

theorem flatDet_mul [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A B : Matrix ι ι (Matrix n n R)) : flatDet (A * B) = flatDet A * flatDet B := by
  rw [flatDet, map_mul, Matrix.det_mul]; rfl

theorem flattenMul [Fintype κ] [Fintype n]
    (A : Matrix ι κ (Matrix n n R)) (B : Matrix κ ν (Matrix n n R)) :
    Matrix.comp ι ν n n R (A * B) =
      Matrix.comp ι κ n n R A * Matrix.comp κ ν n n R B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [Matrix.comp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem flatDet_schur [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (A : Matrix Unit Unit (Matrix n n R)) (B : Matrix Unit κ (Matrix n n R))
    (C : Matrix κ Unit (Matrix n n R)) (D Q : Matrix κ κ (Matrix n n R))
    (hD : D * Q = 1) (hQ : Q * D = 1) :
    flatDet (Matrix.fromBlocks A B C D) = flatDet D * ((A - B * Q * C) () ()).det := by
  let T := Matrix.compRingEquiv κ n R
  letI : Invertible (Matrix.comp κ κ n n R D) :=
    ⟨T Q, show T Q * T D = 1 by rw [← map_mul,hQ,map_one],
      show T D * T Q = 1 by rw [← map_mul,hD,map_one]⟩
  have he : Matrix.comp (Unit ⊕ κ) (Unit ⊕ κ) n n R (Matrix.fromBlocks A B C D) =
      (Matrix.fromBlocks (Matrix.comp Unit Unit n n R A) (Matrix.comp Unit κ n n R B)
        (Matrix.comp κ Unit n n R C) (Matrix.comp κ κ n n R D)).submatrix
        (Equiv.sumProdDistrib Unit κ n) (Equiv.sumProdDistrib Unit κ n) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    cases i <;> cases j <;> rfl
  have hi : ⅟ (Matrix.comp κ κ n n R D) = Matrix.comp κ κ n n R Q := rfl
  rw [flatDet, Matrix.compRingEquiv_apply, he, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks₂₂, hi, ← flattenMul, ← flattenMul]
  have hu (M : Matrix Unit Unit (Matrix n n R)) :
      (Matrix.comp Unit Unit n n R M).det = (M () ()).det := by
    exact Matrix.det_submatrix_equiv_self (Equiv.punitProd n : Unit × n ≃ n) (M () ())
  rw [← hu (A - B * Q * C)]
  rfl

theorem det_one_sub_nilpotent [IsDomain R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (hm : IsNilpotent M) : (1 - M).det = 1 := by
  have hd := degree_eq_zero_of_isUnit (Matrix.isUnit_charpolyRev_of_isNilpotent hm)
  have he : eval 1 M.charpolyRev = (1 - M).det := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite]
  rw [← he, eq_C_of_degree_eq_zero hd, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, eval_C]

variable {k : ℕ} [Algebra ℂ R] [Fintype n] [DecidableEq n]

def evaluatePencil (M : Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
    (X : Fin k → Matrix n n R) :=
  matrixScalarTensor M (1 : Matrix n n R) - ∑ r, matrixScalarTensor (B r) (X r)

theorem evaluatePencil_zero (M : Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ) :
    evaluatePencil M B (fun _ => (0 : Matrix n n R)) = matrixScalarTensor M 1 := by
  ext i j
  simp [evaluatePencil, Matrix.sum_apply]

variable [Fintype ι] [DecidableEq ι]

theorem evaluatePencil_factor (M Q : Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
    (h : M * Q = 1) (X : Fin k → Matrix n n R) :
    evaluatePencil M B X = matrixScalarTensor M (1 : Matrix n n R) *
      (1 - ∑ r, matrixScalarTensor (Q * B r) (X r)) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp only [matrixScalarTensor_mul, one_mul, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rfl

theorem auxiliaryDet [IsDomain R] (D : Matrix ι ι ℂ) (B : Fin k → Matrix ι ι ℂ)
    (Q : Matrix ι ι (NCPolynomial k)) (hd : affinePolynomialMatrix D B * Q = 1)
    (hq : Q * affinePolynomialMatrix D B = 1) (X : Fin k → Matrix n n R) :
    flatDet (evaluatePencil D B X) = flatDet (matrixScalarTensor D (1 : Matrix n n R)) := by
  let S := polynomialMatrixConstant Q
  have h := (affine_polynomial_inverse_constant D B Q hd hq).1
  obtain ⟨a,ha⟩ := affine_polynomial_inverse_jointlyNilpotent D B Q hd hq
  have hn : IsNilpotent (∑ r, matrixScalarTensor (S * B r) (X r)) :=
    ⟨a, matrixScalarTensor_sum_nilpotent _ _ _ ha⟩
  rw [evaluatePencil_factor D S B h,flatDet_mul]
  have he : flatDet (1 - ∑ r, matrixScalarTensor (S * B r) (X r)) = 1 := by
    rw [flatDet,map_sub,map_one]
    exact det_one_sub_nilpotent _ (hn.map (Matrix.compRingEquiv ι n R))
  rw [he,mul_one]

#print axioms auxiliaryDet
end PolynomialWigner.Paper45
