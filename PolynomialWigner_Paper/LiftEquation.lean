import PolynomialWigner_Paper.Schur
import PolynomialWigner.CanonicalSpectralRealization
import PolynomialWigner.RealWordCoefficients

noncomputable section
open Matrix Filter Topology
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ)
set_option maxHeartbeats 1800000
open Pencil.PolynomialSchurRealization

theorem flatMul {ι : Type*} [Fintype ι] (A : Matrix ι ι (Matrix (Fin N) (Fin N) ℂ))
    (V : Matrix ι Unit (Matrix (Fin N) (Fin N) ℂ)) :
    Matrix.comp ι ι (Fin N) (Fin N) ℂ A * flattenUnitColumn V = flattenUnitColumn (A*V) := by
  ext ⟨i,a⟩ b
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,flattenUnitColumn,Matrix.comp_apply,Matrix.sum_apply]

theorem liftEquation :
    (S.schurLift X)ᴴ * P.evaluate 0 Y * S.schurLift Y = evalMatrix p Y := by
  let V := fun Z : Fin k → Matrix (Fin N) (Fin N) ℂ =>
    operatorSchurLift (evalAlgebraMatrix S.inversePolynomial Z) (evalAlgebraMatrix P.schurColumnPolynomial Z)
  let H : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) := fun _ _ => evalMatrix p Y
  have he : matrixSchurPencil (L:=P) Y 0 * V Y = Matrix.fromRows H 0 := by
    unfold matrixSchurPencil V operatorSchurLift
    rw [fromBlocks_mul_fromRows, Matrix.mul_one,Matrix.mul_one,Matrix.mul_neg,Matrix.mul_neg,
        ← Matrix.mul_assoc,← Matrix.mul_assoc, (S.auxiliary_inverse_eval Y).1, Matrix.one_mul, add_neg_cancel]
    apply congrArg (fun M : Matrix Unit Unit (Matrix (Fin N) (Fin N) ℂ) => Matrix.fromRows M (0 : Matrix κ Unit _))
    apply Matrix.ext
    intro i j
    cases i
    cases j
    rw [Matrix.add_apply, Matrix.neg_apply, ←sub_eq_add_neg]
    have h := S.schur_eval Y
    simp only [zero_smul,sub_zero]
    exact h
  rw [evaluate_eq_comp,Pencil.PolynomialSchurRealization.schurLift,Pencil.PolynomialSchurRealization.schurLift,conjTranspose_submatrix,Matrix.mul_assoc,
      submatrix_mul_equiv,flatMul,he,submatrix_mul_equiv]
  ext i j
  simp [flattenUnitColumn,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    operatorSchurLift,Matrix.fromRows,H,Matrix.one_apply,apply_ite]

theorem liftDifference (hp : SelfAdjointPolynomial p) (hX : ∀ r, (X r)ᴴ=X r) :
    (S.schurLift X)ᴴ * (P.evaluate 0 X - P.evaluate 0 Y) * S.schurLift Y =
      evalMatrix p X - evalMatrix p Y := by
  have hh : (P.evaluate 0 X)ᴴ=P.evaluate 0 X := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have hK : ∀ r, star (P.K r b a) = P.K r a b := fun r =>
      congrArg (fun A => A a b) (P.hermitian r)
    have hK₀ : star (P.K₀ b a) = P.K₀ a b := congrArg (fun A => A a b) P.hermitian₀
    have hx : ∀ r, star (X r j i) = X r i j := fun r => congrArg (fun A => A i j) (hX r)
    simp [conjTranspose_apply,Pencil.evaluate,Pencil.constant,star_sum,hK,hK₀,hx,eq_comm,mul_comm]
    split
    · exact hK₀.symm
    · exact (map_zero _).symm
  have h := congrArg Matrix.conjTranspose (liftEquation S Y X)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh,
      ← Matrix.mul_assoc,hp N X hX] at h
  rw [Matrix.mul_sub,Matrix.sub_mul,h,liftEquation]


#print axioms liftDifference
end PolynomialWigner.Paper45
