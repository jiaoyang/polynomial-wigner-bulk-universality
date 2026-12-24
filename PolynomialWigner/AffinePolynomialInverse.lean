import PolynomialWigner.PolynomialInverseNilpotency
import PolynomialWigner.PolynomialSchurData

/-! Every polynomial inverse of an affine free matrix is a finite geometric
inverse after normalization by its constant term. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
set_option maxHeartbeats 1200000

def polynomialMatrixConstant (Q : Matrix κ κ (NCPolynomial k)) : Matrix κ κ ℂ :=
  evalAlgebraMatrix Q (fun _=>0)

theorem affinePolynomialMatrix_constant (D₀ : Matrix κ κ ℂ) (D : Fin k → Matrix κ κ ℂ) :
    evalAlgebraMatrix (affinePolynomialMatrix D₀ D) (fun _=> (0:ℂ))=D₀ := by
  rw [evalAlgebraMatrix_affinePolynomialMatrix]
  ext i j
  simp [matrixScalarTensor,Matrix.sum_apply]

theorem affine_polynomial_inverse_constant (D₀ : Matrix κ κ ℂ) (D : Fin k → Matrix κ κ ℂ)
    (Q : Matrix κ κ (NCPolynomial k))
    (hDQ : affinePolynomialMatrix D₀ D*Q=1)
    (hQD : Q*affinePolynomialMatrix D₀ D=1) :
    D₀*polynomialMatrixConstant Q=1 ∧ polynomialMatrixConstant Q*D₀=1 := by
  constructor
  · have h := congrArg (fun P:Matrix κ κ (NCPolynomial k)=>evalAlgebraMatrix P (fun _=>(0:ℂ))) hDQ
    simpa only [evalAlgebraMatrix_mul,affinePolynomialMatrix_constant,evalAlgebraMatrix_one] using h
  · have h := congrArg (fun P:Matrix κ κ (NCPolynomial k)=>evalAlgebraMatrix P (fun _=>(0:ℂ))) hQD
    simpa only [evalAlgebraMatrix_mul,affinePolynomialMatrix_constant,evalAlgebraMatrix_one] using h

theorem normalized_affine_polynomial_left (D₀ Q₀ : Matrix κ κ ℂ)
    (D : Fin k → Matrix κ κ ℂ) (hQ₀ : Q₀*D₀=1) :
    matrixScalarTensor Q₀ (1:NCPolynomial k)*affinePolynomialMatrix D₀ D=
      1-homogeneousFreePencil (fun r=>Q₀*D r) := by
  unfold affinePolynomialMatrix homogeneousFreePencil
  rw [Matrix.mul_sub,Matrix.mul_sum]
  simp only [matrixScalarTensor_mul,one_mul,hQ₀,matrixScalarTensor_one]

theorem affine_polynomial_inverse_jointlyNilpotent (D₀ : Matrix κ κ ℂ)
    (D : Fin k → Matrix κ κ ℂ) (Q : Matrix κ κ (NCPolynomial k))
    (hDQ : affinePolynomialMatrix D₀ D*Q=1)
    (hQD : Q*affinePolynomialMatrix D₀ D=1) :
    ∃n:ℕ,JointlyNilpotentAt (fun r=>polynomialMatrixConstant Q*D r) n := by
  have hzero := affine_polynomial_inverse_constant D₀ D Q hDQ hQD
  apply jointlyNilpotent_of_polynomial_inverse _ (Q*matrixScalarTensor D₀ (1:NCPolynomial k))
  rw [← normalized_affine_polynomial_left D₀ (polynomialMatrixConstant Q) D hzero.2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (affinePolynomialMatrix D₀ D) Q,hDQ,Matrix.one_mul,
    matrixScalarTensor_mul,one_mul,hzero.2,matrixScalarTensor_one]

section Evaluation
variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]

theorem affine_evaluation_factor (D₀ Q₀ : Matrix κ κ ℂ) (D : Fin k → Matrix κ κ ℂ)
    (hD₀ : D₀*Q₀=1) (s : Fin k → R) :
    matrixScalarTensor D₀ (1:R)-∑r,matrixScalarTensor (D r) (s r)=
      matrixScalarTensor D₀ (1:R)*(1-∑r,matrixScalarTensor (Q₀*D r) (s r)) := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [matrixScalarTensor_mul,one_mul,← Matrix.mul_assoc,hD₀,Matrix.one_mul]

theorem affine_polynomial_inverse_geometric (D₀ : Matrix κ κ ℂ)
    (D : Fin k → Matrix κ κ ℂ) (Q : Matrix κ κ (NCPolynomial k))
    (hDQ : affinePolynomialMatrix D₀ D*Q=1)
    (hQD : Q*affinePolynomialMatrix D₀ D=1)
    (n : ℕ) (hn : JointlyNilpotentAt (fun r=>polynomialMatrixConstant Q*D r) n)
    (s : Fin k → R) :
    evalAlgebraMatrix Q s=
      finiteGeometricSum (∑r,matrixScalarTensor (polynomialMatrixConstant Q*D r) (s r)) n*
        matrixScalarTensor (polynomialMatrixConstant Q) (1:R) := by
  let T := ∑r,matrixScalarTensor (polynomialMatrixConstant Q*D r) (s r)
  have hz : T^n=0 := matrixScalarTensor_sum_nilpotent _ s n hn
  have hzero := affine_polynomial_inverse_constant D₀ D Q hDQ hQD
  have heval : evalAlgebraMatrix Q s*evalAlgebraMatrix (affinePolynomialMatrix D₀ D) s=1 := by
    rw [← evalAlgebraMatrix_mul,hQD,evalAlgebraMatrix_one]
  have hcandidate : evalAlgebraMatrix (affinePolynomialMatrix D₀ D) s*
      (finiteGeometricSum T n*matrixScalarTensor (polynomialMatrixConstant Q) (1:R))=1 := by
    rw [evalAlgebraMatrix_affinePolynomialMatrix,affine_evaluation_factor D₀ _ D hzero.1 s]
    change (matrixScalarTensor D₀ (1:R)*(1-T))*(finiteGeometricSum T n*matrixScalarTensor _ (1:R))=1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (1-T),finiteGeometricSum_left_inverse hz,Matrix.one_mul,
      matrixScalarTensor_mul,one_mul,hzero.1,matrixScalarTensor_one]
  calc
    _ = evalAlgebraMatrix Q s*(evalAlgebraMatrix (affinePolynomialMatrix D₀ D) s*
        (finiteGeometricSum T n*matrixScalarTensor (polynomialMatrixConstant Q) (1:R))) := by rw [hcandidate,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,heval,Matrix.one_mul]

/-- Linear averaging of this actual polynomial inverse times an affine
coefficient inherits the same nilpotency order. -/
theorem affine_polynomial_inverse_averaged_jointlyNilpotent
    (D₀ : Matrix κ κ ℂ) (D : Fin k → Matrix κ κ ℂ) (Q : Matrix κ κ (NCPolynomial k))
    (hDQ : affinePolynomialMatrix D₀ D*Q=1)
    (hQD : Q*affinePolynomialMatrix D₀ D=1)
    (s : Fin k → R) (φ : R →ₗ[ℂ] ℂ) :
    ∃n:ℕ,JointlyNilpotentAt (fun r=>φ.mapMatrix (evalAlgebraMatrix Q s)*D r) n := by
  obtain ⟨n,hn⟩ := affine_polynomial_inverse_jointlyNilpotent D₀ D Q hDQ hQD
  refine ⟨n,?_⟩
  rw [affine_polynomial_inverse_geometric D₀ D Q hDQ hQD n hn s,
    linearMap_matrixTensor_right]
  simp_rw [Matrix.mul_assoc]
  exact averaged_geometric_jointlyNilpotent (fun r=>polynomialMatrixConstant Q*D r) s φ n hn

end Evaluation
end PolynomialWigner
