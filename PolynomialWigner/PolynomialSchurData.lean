import PolynomialWigner.OperatorFM

/-! Literal polynomial Schur data for an arbitrary fixed selfadjoint pencil.
The definition records the article's polynomial auxiliary inverse and exact
Schur identity; it contains no minimality or analytic conclusions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}

def affinePolynomialMatrix {ι κ : Type*} (A : Matrix ι κ ℂ)
    (B : Fin k → Matrix ι κ ℂ) : Matrix ι κ (NCPolynomial k) :=
  matrixScalarTensor A 1-∑r,matrixScalarTensor (B r) (FreeAlgebra.ι ℂ r)

@[simp] theorem affinePolynomialMatrix_apply {ι κ : Type*} (A : Matrix ι κ ℂ)
    (B : Fin k → Matrix ι κ ℂ) (i : ι) (j : κ) :
    affinePolynomialMatrix A B i j=A i j • (1:NCPolynomial k)-∑r,B r i j • FreeAlgebra.ι ℂ r := by
  simp [affinePolynomialMatrix,Matrix.sum_apply]

theorem evalAlgebraMatrix_affinePolynomialMatrix {ι κ R : Type*} [Ring R] [Algebra ℂ R]
    (A : Matrix ι κ ℂ) (B : Fin k → Matrix ι κ ℂ) (s : Fin k → R) :
    evalAlgebraMatrix (affinePolynomialMatrix A B) s=
      matrixScalarTensor A (1:R)-∑r,matrixScalarTensor (B r) (s r) := by
  ext i j
  simp [evalAlgebraMatrix,affinePolynomialMatrix_apply,Matrix.sum_apply,matrixScalarTensor]

namespace Pencil
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (L : Pencil k (Fintype.card κ))

def schurIndexedConstant : Matrix (Unit⊕κ) (Unit⊕κ) ℂ :=
  L.K₀.submatrix (distinguishedIndexEquiv κ) (distinguishedIndexEquiv κ)

def schurIndexedCoefficient (r : Fin k) : Matrix (Unit⊕κ) (Unit⊕κ) ℂ :=
  (L.K r).submatrix (distinguishedIndexEquiv κ) (distinguishedIndexEquiv κ)

def schurPolynomialMatrix : Matrix (Unit⊕κ) (Unit⊕κ) (NCPolynomial k) :=
  affinePolynomialMatrix L.schurIndexedConstant L.schurIndexedCoefficient

def schurAuxiliaryConstant : Matrix κ κ ℂ := L.schurIndexedConstant.toBlocks₂₂

def schurAuxiliaryCoefficient (r : Fin k) : Matrix κ κ ℂ :=
  (L.schurIndexedCoefficient r).toBlocks₂₂

def schurAuxiliaryPolynomial : Matrix κ κ (NCPolynomial k) :=
  affinePolynomialMatrix L.schurAuxiliaryConstant L.schurAuxiliaryCoefficient

def schurRowPolynomial : Matrix Unit κ (NCPolynomial k) := L.schurPolynomialMatrix.toBlocks₁₂

def schurColumnPolynomial : Matrix κ Unit (NCPolynomial k) := L.schurPolynomialMatrix.toBlocks₂₁

def schurDiagonalPolynomial : NCPolynomial k := L.schurPolynomialMatrix (Sum.inl ()) (Sum.inl ())

@[simp] theorem schurPolynomialMatrix_auxiliary : L.schurPolynomialMatrix.toBlocks₂₂=L.schurAuxiliaryPolynomial := by
  ext i j
  simp [schurPolynomialMatrix,schurAuxiliaryPolynomial,schurAuxiliaryConstant,
    schurAuxiliaryCoefficient,Matrix.toBlocks₂₂]

/-- A polynomial Schur linearization of the specified polynomial, for this
fixed pencil and this actual auxiliary polynomial inverse. -/
structure PolynomialSchurRealization (p : NCPolynomial k) where
  inversePolynomial : Matrix κ κ (NCPolynomial k)
  auxiliary_mul_inverse : L.schurAuxiliaryPolynomial*inversePolynomial=1
  inverse_mul_auxiliary : inversePolynomial*L.schurAuxiliaryPolynomial=1
  schur : L.schurDiagonalPolynomial-
    (L.schurRowPolynomial*inversePolynomial*L.schurColumnPolynomial) () ()=p

end Pencil
end PolynomialWigner
