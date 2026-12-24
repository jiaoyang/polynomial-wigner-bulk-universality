import PolynomialWigner.MinimalSchurDecomposition
import PolynomialWigner.PolynomialBlockL2

/-! Bounded fixed polynomial Schur coefficients for the actual minimal pencil. -/
noncomputable section
open scoped BigOperators Matrix.L2OpNorm
namespace PolynomialWigner
set_option maxHeartbeats 1200000

section Adjoint
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem l2OpNorm_le_of_action (A : Matrix ι κ ℂ) (C : ℝ) (hC : 0≤C)
    (hA : L2ActionBound A C) : ‖A‖≤C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A.mulVec x)‖≤C*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow,PiLp.norm_sq_eq_of_L2,WithLp.equiv_symm_pi_apply] using hA x

theorem L2ActionBound.conjTranspose {A : Matrix ι κ ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (hC : 0≤C) : L2ActionBound A.conjTranspose C := by
  apply (l2ActionBound_opNorm A.conjTranspose).mono (by positivity)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact l2OpNorm_le_of_action A C hC hA
end Adjoint

section Polynomial
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def minimalSchurBackgroundPolynomial (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    Matrix (Unit ⊕ κ) (Unit ⊕ κ) (NCPolynomial k) :=
  operatorSchurBackground (m:=Unit) (minimalAuxiliaryPolynomialInverse p b₀ hb hr B)

def minimalSchurLiftPolynomial (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    Matrix (Unit ⊕ κ) Unit (NCPolynomial k) :=
  operatorSchurLift (minimalAuxiliaryPolynomialInverse p b₀ hb hr B)
    (minimalPolynomialPencil p b₀ hb hr B).toBlocks₂₁

variable (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))

section Evaluation
variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]

theorem minimalSchurBackgroundPolynomial_eval (X : Fin k → R) :
    evalAlgebraMatrix (minimalSchurBackgroundPolynomial p b₀ hb hr B) X =
      operatorSchurBackground (m:=Unit) (minimalOperatorAuxiliaryInverse p b₀ hb hr B X) := by
  have hQ := minimalAuxiliaryPolynomialInverse_eval p b₀ hb hr B X
  ext i j
  cases i <;> cases j <;> simp [minimalSchurBackgroundPolynomial,operatorSchurBackground,
    evalAlgebraMatrix,Matrix.map_apply,Matrix.fromBlocks] at *
  rename_i i j
  exact congrArg (fun A=>A i j) hQ

theorem minimalSchurLiftPolynomial_eval (X : Fin k → R) :
    evalAlgebraMatrix (minimalSchurLiftPolynomial p b₀ hb hr B) X =
      operatorSchurLift (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
        (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁ := by
  have hb' : evalAlgebraMatrix (minimalPolynomialPencil p b₀ hb hr B).toBlocks₂₁ X =
      (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁ := by
    have h := minimalPolynomialPencil_eval p b₀ hb hr B X
    exact congrArg Matrix.toBlocks₂₁ h
  have hmul := evalAlgebraMatrix_mul (minimalAuxiliaryPolynomialInverse p b₀ hb hr B)
    (minimalPolynomialPencil p b₀ hb hr B).toBlocks₂₁ X
  rw [minimalAuxiliaryPolynomialInverse_eval,hb'] at hmul
  ext i j
  cases i with
  | inl a =>
    cases a; cases j
    simp [minimalSchurLiftPolynomial,operatorSchurLift,evalAlgebraMatrix,Matrix.fromRows]
  | inr a =>
    have h := congrArg (fun A=>A a j) hmul
    simpa [minimalSchurLiftPolynomial,operatorSchurLift,evalAlgebraMatrix,Matrix.fromRows] using congrArg Neg.neg h
end Evaluation

section Bound
variable {N : ℕ} [NeZero N]
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (hR : 1≤R)
    (hX : ∀ r,‖X r‖≤R)

include hR hX

theorem minimalSchurBackground_l2_bound :
    L2ActionBound (minimalSchurBackground p b₀ hb hr B X)
      (polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb hr B) R) := by
  have h := l2ActionBound_evalPolynomialMatrix (minimalSchurBackgroundPolynomial p b₀ hb hr B) X R hR hX
  rw [evalPolynomialMatrix_eq_comp,minimalSchurBackgroundPolynomial_eval] at h
  exact h.submatrix_equiv _ _

theorem minimalSchurLift_l2_bound :
    L2ActionBound (minimalSchurLift p b₀ hb hr B X)
      (polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb hr B) R) := by
  have h := l2ActionBound_evalPolynomialMatrix (minimalSchurLiftPolynomial p b₀ hb hr B) X R hR hX
  rw [evalPolynomialMatrix_eq_comp,minimalSchurLiftPolynomial_eval] at h
  exact h.submatrix_equiv
    (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
    (Equiv.uniqueProd (Fin N) Unit).symm

/-- Both lift directions have the same constant, chosen independently of N. -/
theorem minimalSchurLift_adjoint_l2_bound :
    L2ActionBound (minimalSchurLift p b₀ hb hr B X).conjTranspose
      (polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb hr B) R) :=
  (minimalSchurLift_l2_bound p b₀ hb hr B X R hR hX).conjTranspose (polynomialBlockL2Constant_nonneg _ _)

end Bound
end Polynomial
end PolynomialWigner
