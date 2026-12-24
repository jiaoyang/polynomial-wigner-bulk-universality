import PolynomialWigner.PolynomialSchurData
import PolynomialWigner.FockSchurBounds

/-! The physical Fock branch for every literal polynomial Schur realization,
without minimality or any assumed limiting Dyson data. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
set_option maxHeartbeats 1600000
namespace Pencil
variable (L : Pencil k (Fintype.card κ))

theorem schurIndexedConstant_hermitian : L.schurIndexedConstant.conjTranspose=L.schurIndexedConstant := by
  rw [schurIndexedConstant,Matrix.conjTranspose_submatrix,L.hermitian₀]

theorem schurIndexedCoefficient_hermitian (r : Fin k) :
    (L.schurIndexedCoefficient r).conjTranspose=L.schurIndexedCoefficient r := by
  rw [schurIndexedCoefficient,Matrix.conjTranspose_submatrix,L.hermitian]

theorem schurPolynomialMatrix_fock_hermitian :
    (evalAlgebraMatrix L.schurPolynomialMatrix Fock.semicircular).conjTranspose=
      evalAlgebraMatrix L.schurPolynomialMatrix Fock.semicircular := by
  have h₀ (i j) : star (L.schurIndexedConstant j i)=L.schurIndexedConstant i j :=
    congrArg (fun M=>M i j) L.schurIndexedConstant_hermitian
  have hK (r:Fin k) (i j) : star (L.schurIndexedCoefficient r j i)=L.schurIndexedCoefficient r i j :=
    congrArg (fun M=>M i j) (L.schurIndexedCoefficient_hermitian r)
  have hS (r:Fin k) : star (Fock.semicircular r)=Fock.semicircular r := Fock.semicircular_selfAdjoint r
  rw [schurPolynomialMatrix,evalAlgebraMatrix_affinePolynomialMatrix]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply,Matrix.sub_apply,Matrix.sum_apply,matrixScalarTensor_apply,
    star_sub,star_sum,star_smul,star_one,hS,h₀,hK]

theorem schurAuxiliaryPolynomial_fock_hermitian :
    (evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular).conjTranspose=
      evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular := by
  apply Matrix.ext
  intro i j
  have h := congrArg (fun M=>M (Sum.inr i) (Sum.inr j)) L.schurPolynomialMatrix_fock_hermitian
  simpa [schurAuxiliaryPolynomial,schurAuxiliaryConstant,schurAuxiliaryCoefficient,
    schurPolynomialMatrix,evalAlgebraMatrix,Matrix.conjTranspose_apply,
    affinePolynomialMatrix_apply,Matrix.toBlocks₂₂] using h

theorem schurRowPolynomial_fock_eq_adjoint_column :
    evalAlgebraMatrix L.schurRowPolynomial Fock.semicircular=
      (evalAlgebraMatrix L.schurColumnPolynomial Fock.semicircular).conjTranspose := by
  apply Matrix.ext
  intro i j
  exact (congrArg (fun M=>M (Sum.inl i) (Sum.inr j)) L.schurPolynomialMatrix_fock_hermitian).symm

theorem operatorPencil_eq_polynomialSchur (z : ℂ) :
    Fock.operatorPencil (L.constant z) L.K=
      (Matrix.fromBlocks (fun _ _:Unit=>evalStarAlgebra L.schurDiagonalPolynomial Fock.semicircular-z • 1)
        (evalAlgebraMatrix L.schurRowPolynomial Fock.semicircular)
        (evalAlgebraMatrix L.schurColumnPolynomial Fock.semicircular)
        (evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular)).submatrix
          (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (distinguishedIndexEquiv κ).surjective i
  obtain ⟨j,rfl⟩ := (distinguishedIndexEquiv κ).surjective j
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j
  · cases i; cases j
    simp [Fock.operatorPencil,Fock.operatorTensor,Pencil.constant,distinguished,evalStarAlgebra,
      evalAlgebraMatrix,schurDiagonalPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.sum_apply,sub_smul,distinguishedIndexEquiv]
    module
  · cases i
    simp [Fock.operatorPencil,Fock.operatorTensor,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurRowPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.sum_apply,distinguishedIndexEquiv]
  · cases j
    simp [Fock.operatorPencil,Fock.operatorTensor,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurColumnPolynomial,schurPolynomialMatrix,affinePolynomialMatrix_apply,
      schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Matrix.sum_apply,distinguishedIndexEquiv]
  · simp [Fock.operatorPencil,Fock.operatorTensor,Pencil.constant,distinguished,
      evalAlgebraMatrix,schurAuxiliaryPolynomial,schurAuxiliaryConstant,schurAuxiliaryCoefficient,
      affinePolynomialMatrix_apply,schurIndexedConstant,schurIndexedCoefficient,Matrix.toBlocks₂₂,
      Matrix.sum_apply,distinguishedIndexEquiv]

namespace PolynomialSchurRealization
variable {L} {p : NCPolynomial k} (S : L.PolynomialSchurRealization p)

theorem fock_auxiliary_inverse :
    evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular*
      evalAlgebraMatrix S.inversePolynomial Fock.semicircular=1 ∧
    evalAlgebraMatrix S.inversePolynomial Fock.semicircular*
      evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular=1 := by
  constructor
  · rw [← evalAlgebraMatrix_mul,S.auxiliary_mul_inverse,evalAlgebraMatrix_one]
  · rw [← evalAlgebraMatrix_mul,S.inverse_mul_auxiliary,evalAlgebraMatrix_one]

theorem fock_schur :
    evalStarAlgebra L.schurDiagonalPolynomial Fock.semicircular-
      ((evalAlgebraMatrix L.schurColumnPolynomial Fock.semicircular).conjTranspose*
        evalAlgebraMatrix S.inversePolynomial Fock.semicircular*
        evalAlgebraMatrix L.schurColumnPolynomial Fock.semicircular) () ()=
      evalStarAlgebra p Fock.semicircular := by
  rw [← L.schurRowPolynomial_fock_eq_adjoint_column,← evalAlgebraMatrix_mul,← evalAlgebraMatrix_mul]
  have h := congrArg (FreeAlgebra.lift ℂ Fock.semicircular) S.schur
  simpa only [map_sub,evalStarAlgebra,evalAlgebraMatrix,Matrix.map_apply] using h

/-- All physical Fock Schur fields are obtained by evaluation of the supplied
polynomial identities for this exact pencil. -/
def fockSchurRealization (hp : SelfAdjointPolynomial p) : FockSchurRealization (ι:=κ) L where
  polynomial := evalStarAlgebra p Fock.semicircular
  polynomial_selfAdjoint := hp.evalStarAlgebra Fock.semicircular Fock.semicircular_selfAdjoint
  diagonal := evalStarAlgebra L.schurDiagonalPolynomial Fock.semicircular
  auxiliary := evalAlgebraMatrix L.schurAuxiliaryPolynomial Fock.semicircular
  auxiliaryInverse := evalAlgebraMatrix S.inversePolynomial Fock.semicircular
  column := evalAlgebraMatrix L.schurColumnPolynomial Fock.semicircular
  auxiliary_hermitian := L.schurAuxiliaryPolynomial_fock_hermitian
  auxiliary_mul_inverse := S.fock_auxiliary_inverse.1
  inverse_mul_auxiliary := S.fock_auxiliary_inverse.2
  schur := S.fock_schur
  pencil_eq z := by rw [← L.schurRowPolynomial_fock_eq_adjoint_column]; exact L.operatorPencil_eq_polynomialSchur z

end PolynomialSchurRealization
end Pencil
end PolynomialWigner
