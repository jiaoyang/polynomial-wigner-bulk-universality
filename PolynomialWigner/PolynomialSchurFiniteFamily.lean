import PolynomialWigner.PolynomialSchurMatrix
import PolynomialWigner.PolynomialSchurLimit
import PolynomialWigner.PolynomialSchurFamily

/-! A literal polynomial Schur realization gives the actual finite-matrix
Schur family, with fixed polynomial background and lift and size-independent
operator bounds. No minimality or analytic estimate is assumed. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
namespace PolynomialWigner
namespace Pencil.PolynomialSchurRealization
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {L : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
variable (S : L.PolynomialSchurRealization p)
set_option maxHeartbeats 1200000

def liftPolynomial : Matrix (Unit⊕κ) Unit (NCPolynomial k) :=
  operatorSchurLift S.inversePolynomial L.schurColumnPolynomial

section Algebra
variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]

theorem backgroundPolynomial_eval (X : Fin k→R) :
    evalAlgebraMatrix S.backgroundPolynomial X=
      (operatorSchurBackground (m:=Unit) (evalAlgebraMatrix S.inversePolynomial X)).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  apply Matrix.ext
  intro i j
  rcases he : (distinguishedIndexEquiv κ).symm i with a|a <;>
    rcases hf : (distinguishedIndexEquiv κ).symm j with b|b
  all_goals simp [backgroundPolynomial,operatorSchurBackground,Matrix.submatrix_apply,
    he,hf,Matrix.fromBlocks,evalAlgebraMatrix,evalStarAlgebra]

theorem liftPolynomial_eval (X : Fin k→R) :
    evalAlgebraMatrix S.liftPolynomial X=
      operatorSchurLift (evalAlgebraMatrix S.inversePolynomial X)
        (evalAlgebraMatrix L.schurColumnPolynomial X) := by
  have hmul := evalAlgebraMatrix_mul S.inversePolynomial L.schurColumnPolynomial X
  ext i j
  cases i with
  | inl a =>
    cases a; cases j
    simp [liftPolynomial,operatorSchurLift,evalAlgebraMatrix,Matrix.fromRows]
  | inr a =>
    have h := congrArg (fun A=>A a j) hmul
    simpa [liftPolynomial,operatorSchurLift,evalAlgebraMatrix,Matrix.fromRows] using congrArg Neg.neg h
end Algebra

section Finite
variable {N : ℕ}

def schurBackground (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Fintype.card κ+1)×Fin N) (Fin (Fintype.card κ+1)×Fin N) ℂ :=
  evalPolynomialMatrix S.backgroundPolynomial X

def schurLift (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Fintype.card κ+1)×Fin N) (Fin N) ℂ :=
  (flattenUnitColumn (operatorSchurLift (evalAlgebraMatrix S.inversePolynomial X)
    (evalAlgebraMatrix L.schurColumnPolynomial X))).submatrix
      (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) id

theorem schurBackground_eq_comp (X : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    S.schurBackground X=
      (Matrix.comp (Unit⊕κ) (Unit⊕κ) (Fin N) (Fin N) ℂ
        (operatorSchurBackground (m:=Unit) (evalAlgebraMatrix S.inversePolynomial X))).submatrix
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
          (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  rw [schurBackground,evalPolynomialMatrix_eq_comp,S.backgroundPolynomial_eval]
  rfl

theorem schurBackground_hermitian (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r) : (S.schurBackground X).conjTranspose=S.schurBackground X := by
  rw [S.schurBackground_eq_comp,Matrix.conjTranspose_submatrix,←matrixComp_conjTranspose,
    operatorSchurBackground_hermitian _ (S.inversePolynomial_eval_hermitian X hX)]

theorem schur_decomposition (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    (L.evaluate z X)⁻¹=S.schurBackground X+
      S.schurLift X*(evalMatrix p X-z • 1)⁻¹*(S.schurLift X).conjTranspose := by
  rw [S.inverse_eq_comp hp X hX z hz]
  unfold matrixSchurInverse
  rw [operatorSchurInverse_decomposition _ _ _ (S.inversePolynomial_eval_hermitian X hX),
    matrixComp_add,flattenUnitColumn_sandwich]
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [submatrix_sandwich,S.schurBackground_eq_comp]
  rfl

/-- The actual representation of the given pencil at every Hermitian input. -/
def schurRepresentation (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) :
    L.SchurRepresentation X where
  H := evalMatrix p X
  D := S.schurBackground X
  V := S.schurLift X
  hermitian_H := hp N X hX
  hermitian_D := S.schurBackground_hermitian X hX
  inverse_eq := S.schur_decomposition hp X hX


@[simp] theorem schurRepresentation_H (hp : SelfAdjointPolynomial p)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) :
    (S.schurRepresentation hp X hX).H=evalMatrix p X := rfl

@[simp] theorem schurBackground_first_block (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) : S.schurBackground X (0,i) (0,j)=0 := by
  rw [S.schurBackground_eq_comp]
  change operatorSchurBackground (m:=Unit) (evalAlgebraMatrix S.inversePolynomial X)
    (Sum.inl ()) (Sum.inl ()) i j=0
  rfl

@[simp] theorem schurLift_first_block (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (i j : Fin N) : S.schurLift X (0,i) j=if i=j then 1 else 0 := by
  change operatorSchurLift (evalAlgebraMatrix S.inversePolynomial X)
    (evalAlgebraMatrix L.schurColumnPolynomial X) (Sum.inl ()) () i j=_
  simp [operatorSchurLift,Matrix.fromRows,Matrix.one_apply]

theorem schurLift_l2_bound [NeZero N] (X : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (R : ℝ) (hR : 1≤R) (hX : ∀r,‖X r‖≤R) :
    L2ActionBound (S.schurLift X) (polynomialBlockL2Constant S.liftPolynomial R) := by
  have h := l2ActionBound_evalPolynomialMatrix S.liftPolynomial X R hR hX
  rw [evalPolynomialMatrix_eq_comp,S.liftPolynomial_eval] at h
  exact h.submatrix_equiv
    (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
    (Equiv.uniqueProd (Fin N) Unit).symm
end Finite

/-- All finite-matrix Schur controls follow from the literal polynomial
realization. Both polynomial bounds are fixed before the physical size. -/
def polynomialSchurFamily (hp : SelfAdjointPolynomial p) : L.PolynomialSchurFamily where
  backgroundPolynomial := S.backgroundPolynomial
  backgroundBound := polynomialBlockL2Constant S.backgroundPolynomial
  liftBound := polynomialBlockL2Constant S.liftPolynomial
  backgroundBound_nonneg := polynomialBlockL2Constant_nonneg _
  liftBound_nonneg := polynomialBlockL2Constant_nonneg _
  backgroundBound_polynomial := polynomialBlockL2Constant_cutoffPolynomialBound _
  liftBound_polynomial := polynomialBlockL2Constant_cutoffPolynomialBound _
  representation := S.schurRepresentation hp
  background_eq _ _ := rfl
  background_action := by
    intro N hN X hX R hR hbound
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact l2ActionBound_evalPolynomialMatrix S.backgroundPolynomial X R hR
      (fun r=>l2OpNorm_le_of_action _ R (by linarith) (hbound r))
  lift_action := by
    intro N hN X hX R hR hbound
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    exact S.schurLift_l2_bound X R hR
      (fun r=>l2OpNorm_le_of_action _ R (by linarith) (hbound r))

end Pencil.PolynomialSchurRealization
end PolynomialWigner
