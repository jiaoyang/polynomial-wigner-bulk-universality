import PolynomialWigner.PolynomialSchurData
import PolynomialWigner.MinimalPencilShift

/-! The canonical descriptor supplies the two-sided polynomial identities of Definition 2.1. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Module
set_option maxHeartbeats 1200000
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
  (b : PolynomialMinimalState p)
  (hN : ∀ r, polynomialMinimalTuple p r b = 0)
  (hb : polynomialReciprocalOutput p b = 1)
  (hr : DescriptorReachable (polynomialReciprocalTuple p) b)
  (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
  (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b) =
    star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b)))
  (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

theorem pencilGenerators :
    (polynomialMinimalPencil p hp b hb hr hs B).schurPolynomialMatrix =
      minimalOperatorPencil p b hb hr B (FreeAlgebra.ι ℂ) 0 := by
  let P := polynomialMinimalPencil p hp b hb hr hs B
  have hc : P.schurIndexedConstant = minimalIndexedConstant p b hb hr B := by
    change ((minimalIndexedConstant p b hb hr B).submatrix
      (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm).submatrix
        (distinguishedIndexEquiv κ) (distinguishedIndexEquiv κ) = _
    ext i j
    simp [Matrix.submatrix_apply]
  have hk (r) : P.schurIndexedCoefficient r = minimalIndexedCoefficient p b hb hr B r := by
    change ((minimalIndexedCoefficient p b hb hr B r).submatrix
      (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm).submatrix
        (distinguishedIndexEquiv κ) (distinguishedIndexEquiv κ) = _
    ext i j
    simp [Matrix.submatrix_apply]
  change P.schurPolynomialMatrix = _
  rw [Pencil.schurPolynomialMatrix, hc, funext hk, affinePolynomialMatrix,
    minimalOperatorPencil_eq_coefficients, zero_smul, sub_zero]

/- Generalize OperatorMinimalPencil.operator_schur_eq_of_polynomial_column by removing its
unused star-algebra assumptions. The free coefficient ring needs only multiplication. -/
theorem schurFromColumn {R : Type*} [Ring R] {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a f : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D Q : Matrix n n R)
    (U : Matrix (m ⊕ n) m R) (hU : U.toRows₁ = 1)
    (hL : Matrix.fromBlocks a B C D * U = Matrix.fromRows f 0)
    (hQ : Q * D = 1) : a - B * Q * C = f := by
  have hu : U = Matrix.fromRows 1 U.toRows₂ := by rw [← hU, Matrix.fromRows_toRows]
  rw [hu, Matrix.fromBlocks_mul_fromRows] at hL
  have ht := congrArg Matrix.toRows₁ hL
  have hb := congrArg Matrix.toRows₂ hL
  simp only [Matrix.toRows₁_fromRows, Matrix.mul_one] at ht
  simp only [Matrix.toRows₂_fromRows, Matrix.mul_one] at hb
  have hv : U.toRows₂ = -(Q * C) := by
    have he := congrArg (fun M => Q * M) hb
    change Q * (C + D * U.toRows₂) = Q * 0 at he
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  rw [hv, Matrix.mul_neg, ← Matrix.mul_assoc] at ht
  simpa only [sub_eq_add_neg] using ht

include hN ho in
theorem polynomialCertificate :
    Nonempty ((polynomialMinimalPencil p hp b hb hr hs B).PolynomialSchurRealization p) := by
  let P := polynomialMinimalPencil p hp b hb hr hs B
  let x : Fin k → NCPolynomial k := FreeAlgebra.ι ℂ
  let Q := minimalOperatorAuxiliaryInverse p b hb hr B x
  have hP : P.schurPolynomialMatrix = minimalOperatorPencil p b hb hr B x 0 :=
    pencilGenerators p hp b hb hr hs B
  have hd : P.schurAuxiliaryPolynomial = minimalOperatorAuxiliary p b hb hr B x := by
    rw [← P.schurPolynomialMatrix_auxiliary, hP, minimalOperatorPencil_auxiliary p b hb hr hs]
  have hinv : P.schurAuxiliaryPolynomial * Q = 1 ∧ Q * P.schurAuxiliaryPolynomial = 1 := by
    rw [hd]
    exact minimalOperatorAuxiliary_inverse p b hN hb hr ho hs B x
  obtain ⟨U,hu,hl⟩ := minimalOperatorPencil_polynomial_column p b hN hb hr hs B x 0
  have hx : FreeAlgebra.lift ℂ x = AlgHom.id ℂ (NCPolynomial k) := by
    ext i
    simp [x]
  rw [← hP, evalStarAlgebra, hx, AlgHom.id_apply, zero_smul, sub_zero] at hl
  have hblock : Matrix.fromBlocks P.schurPolynomialMatrix.toBlocks₁₁
      P.schurRowPolynomial P.schurColumnPolynomial P.schurAuxiliaryPolynomial =
      P.schurPolynomialMatrix := by
    rw [← P.schurPolynomialMatrix_auxiliary]
    exact Matrix.fromBlocks_toBlocks _
  rw [← hblock] at hl
  have eq := schurFromColumn _ _ _ _ _ Q U hu hl hinv.2
  exact ⟨⟨Q, hinv.1, hinv.2, congrArg (fun A => A () ()) eq⟩⟩

#print axioms polynomialCertificate
end PolynomialWigner.Paper45
