import PolynomialWigner.Algebra
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Schur inversion over an arbitrary noncommutative coefficient ring.
Unlike determinant-based formulas, these identities apply directly to bounded
operators on the full Fock Hilbert space. -/
noncomputable section
namespace PolynomialWigner
open Matrix
variable {R m n : Type*} [Ring R] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- The actual inverse assembled from the two triangular factors and the
inverses of the physical Schur complement and auxiliary block. -/
def operatorSchurInverse (B : Matrix m n R) (C : Matrix n m R)
    (Q : Matrix n n R) (g : Matrix m m R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 1 0 (-(Q * C)) 1 * Matrix.fromBlocks g 0 0 Q *
    Matrix.fromBlocks 1 (-(B * Q)) 0 1

theorem operatorSchurInverse_blocks (B : Matrix m n R) (C : Matrix n m R)
    (Q : Matrix n n R) (g : Matrix m m R) :
    operatorSchurInverse B C Q g =
      Matrix.fromBlocks g (-(g * B * Q)) (-(Q * C * g))
        (Q + Q * C * g * B * Q) := by
  simp [operatorSchurInverse, Matrix.fromBlocks_multiply, Matrix.mul_assoc, add_comm]

/-- The noncommutative block Gaussian factorization. -/
theorem operatorSchur_factorization (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (hDQ : D * Q = 1) (hQD : Q * D = 1) :
    Matrix.fromBlocks A B C D =
      Matrix.fromBlocks 1 (B * Q) 0 1 *
        Matrix.fromBlocks (A - B * Q * C) 0 0 D *
          Matrix.fromBlocks 1 0 (Q * C) 1 := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
  have hBD : B * Q * D = B := by rw [Matrix.mul_assoc, hQD, Matrix.mul_one]
  have hDC : D * (Q * C) = C := by rw [← Matrix.mul_assoc, hDQ, Matrix.one_mul]
  rw [hBD, hDC, ← Matrix.mul_assoc, sub_add_cancel]

/-- Both inverse identities for the concrete Schur formula. -/
theorem operatorSchurInverse_two_sided (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R) (g : Matrix m m R)
    (hDQ : D * Q = 1) (hQD : Q * D = 1)
    (hSg : (A - B * Q * C) * g = 1) (hgS : g * (A - B * Q * C) = 1) :
    Matrix.fromBlocks A B C D * operatorSchurInverse B C Q g = 1 ∧
      operatorSchurInverse B C Q g * Matrix.fromBlocks A B C D = 1 := by
  let U : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 (B * Q) 0 1
  let Ui : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 (-(B * Q)) 0 1
  let V : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 0 (Q * C) 1
  let Vi : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks 1 0 (-(Q * C)) 1
  let T : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks (A - B * Q * C) 0 0 D
  let Ti : Matrix (m ⊕ n) (m ⊕ n) R := Matrix.fromBlocks g 0 0 Q
  have hU : U * Ui = 1 := by simp [U, Ui, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hUi : Ui * U = 1 := by simp [U, Ui, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hV : V * Vi = 1 := by simp [V, Vi, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hVi : Vi * V = 1 := by simp [V, Vi, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hT : T * Ti = 1 := by
    simp [T, Ti, Matrix.fromBlocks_multiply, hSg, hDQ, Matrix.fromBlocks_one]
  have hTi : Ti * T = 1 := by
    simp [T, Ti, Matrix.fromBlocks_multiply, hgS, hQD, Matrix.fromBlocks_one]
  have hL : Matrix.fromBlocks A B C D = U * T * V :=
    operatorSchur_factorization A B C D Q hDQ hQD
  have hG : operatorSchurInverse B C Q g = Vi * Ti * Ui := rfl
  rw [hL, hG]
  constructor
  · calc
      (U * T * V) * (Vi * Ti * Ui) = U * T * (V * Vi) * Ti * Ui := by simp [Matrix.mul_assoc]
      _ = U * (T * Ti) * Ui := by rw [hV]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hT]; simpa using hU
  · calc
      (Vi * Ti * Ui) * (U * T * V) = Vi * Ti * (Ui * U) * T * V := by simp [Matrix.mul_assoc]
      _ = Vi * (Ti * T) * V := by rw [hUi]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hTi]; simpa using hVi

/-- The physical block of the operator-valued inverse is exactly `g`. -/
@[simp] theorem operatorSchurInverse_physical_block (B : Matrix m n R)
    (C : Matrix n m R) (Q : Matrix n n R) (g : Matrix m m R) :
    (operatorSchurInverse B C Q g).toBlocks₁₁ = g := by
  rw [operatorSchurInverse_blocks]
  rfl

end PolynomialWigner
