import PolynomialWigner.PolynomialSchurRegularity
import PolynomialWigner.PolynomialBlockTraceConcentration

/-! The auxiliary limit is the vacuum trace of the literal polynomial
Schur background, with the numbering of the original pencil. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
namespace Pencil.PolynomialSchurRealization
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)

def backgroundPolynomial : Matrix (Fin (Fintype.card κ+1))
    (Fin (Fintype.card κ+1)) (NCPolynomial k) :=
  (Matrix.fromBlocks (0:Matrix Unit Unit (NCPolynomial k)) 0 0 S.inversePolynomial).submatrix
    (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm

theorem fock_limit_eq_polynomialBlockTraceLimit (hp : SelfAdjointPolynomial p) :
    (S.fockSchurRealization hp).limit=
      WignerInput.polynomialBlockTraceLimit S.backgroundPolynomial := by
  apply Matrix.ext
  intro i j
  change Fock.expectation ((Matrix.fromBlocks 0 0 0
    (evalAlgebraMatrix S.inversePolynomial Fock.semicircular))
    ((distinguishedIndexEquiv κ).symm i) ((distinguishedIndexEquiv κ).symm j))=
      Fock.expectation (evalStarAlgebra (S.backgroundPolynomial i j) Fock.semicircular)
  rcases he : (distinguishedIndexEquiv κ).symm i with a|a <;>
    rcases hf : (distinguishedIndexEquiv κ).symm j with b|b
  all_goals simp [backgroundPolynomial,Matrix.submatrix_apply,he,hf,Matrix.fromBlocks,
    evalAlgebraMatrix,evalStarAlgebra]

end Pencil.PolynomialSchurRealization
end PolynomialWigner
