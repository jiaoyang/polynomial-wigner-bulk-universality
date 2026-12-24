import PolynomialWigner.MinimalPolynomialGrowth
import PolynomialWigner.ActualSchurRows

/-! The exact Schur lift of the actual minimal polynomial pencil. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

section Generic
variable {R m n : Type*} [Ring R] [StarRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def operatorSchurBackground (Q : Matrix n n R) : Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks 0 0 0 Q

def operatorSchurLift (Q : Matrix n n R) (b : Matrix n m R) : Matrix (m ⊕ n) m R :=
  Matrix.fromRows 1 (-(Q*b))

theorem operatorSchurInverse_decomposition (Q : Matrix n n R) (b : Matrix n m R)
    (g : Matrix m m R) (hQ : Q.conjTranspose=Q) :
    operatorSchurInverse b.conjTranspose b Q g =
      operatorSchurBackground Q + operatorSchurLift Q b*g*(operatorSchurLift Q b).conjTranspose := by
  rw [operatorSchurInverse_blocks]
  simp [operatorSchurBackground,operatorSchurLift,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,hQ,Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols,Matrix.fromBlocks_add,Matrix.mul_assoc]

theorem operatorSchurBackground_hermitian (Q : Matrix n n R) (hQ : Q.conjTranspose=Q) :
    (operatorSchurBackground (m:=m) Q).conjTranspose=operatorSchurBackground Q := by
  simp [operatorSchurBackground,Matrix.fromBlocks_conjTranspose,hQ]
end Generic

section Flatten
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

def flattenUnitColumn (V : Matrix ι Unit (Matrix n n ℂ)) : Matrix (ι × n) n ℂ :=
  fun i j => V i.1 () i.2 j

theorem flattenUnitColumn_sandwich (V : Matrix ι Unit (Matrix n n ℂ)) (g : Matrix Unit Unit (Matrix n n ℂ)) :
    Matrix.comp ι ι n n ℂ (V*g*V.conjTranspose) =
      flattenUnitColumn V*g () ()*(flattenUnitColumn V).conjTranspose := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [Matrix.comp_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.conjTranspose_apply,
    Matrix.sum_apply,flattenUnitColumn,Matrix.of_apply]

variable {κ : Type*}

theorem submatrix_sandwich (V : Matrix ι n ℂ) (g : Matrix n n ℂ) (e : κ → ι) :
    (V*g*V.conjTranspose).submatrix e e =
      V.submatrix e id*g*(V.submatrix e id).conjTranspose := by
  ext i j
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.conjTranspose_apply]
end Flatten

section Minimal
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def minimalSchurBackground (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Fintype.card κ+1) × Fin N) (Fin (Fintype.card κ+1) × Fin N) ℂ :=
  (Matrix.comp (Unit ⊕ κ) (Unit ⊕ κ) (Fin N) (Fin N) ℂ
    (operatorSchurBackground (m:=Unit) (minimalOperatorAuxiliaryInverse p b₀ hb hr B X))).submatrix
      (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
      (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))

def minimalSchurLift (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (Fintype.card κ+1) × Fin N) (Fin N) ℂ :=
  (flattenUnitColumn (operatorSchurLift (minimalOperatorAuxiliaryInverse p b₀ hb hr B X)
    (minimalOperatorPencil p b₀ hb hr B X 0).toBlocks₂₁)).submatrix
      (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) id

variable (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose=X r)

include hp hN ho hs hX

theorem minimalSchurBackground_hermitian :
    (minimalSchurBackground p b₀ hb hr B X).conjTranspose=minimalSchurBackground p b₀ hb hr B X := by
  have hQ := minimalOperatorAuxiliaryInverse_hermitian p hp b₀ hN hb hr ho hs B X hX
  unfold minimalSchurBackground
  rw [Matrix.conjTranspose_submatrix,←matrixComp_conjTranspose,
    operatorSchurBackground_hermitian _ hQ]

/-- Formula (3.18) for the actual minimal pencil, with a background and lift
independent of the spectral parameter. -/
theorem polynomialMinimalPencil_schur_decomposition (z : ℂ) (hz : z.im≠0) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X)⁻¹ =
      minimalSchurBackground p b₀ hb hr B X +
        minimalSchurLift p b₀ hb hr B X*(evalMatrix p X-z • 1)⁻¹*
          (minimalSchurLift p b₀ hb hr B X).conjTranspose := by
  have hQ := minimalOperatorAuxiliaryInverse_hermitian p hp b₀ hN hb hr ho hs B X hX
  rw [polynomialMinimalPencil_inverse_eq_comp p hp b₀ hN hb hr ho hs B X hX z hz]
  unfold minimalMatrixSchurInverse
  rw [operatorSchurInverse_decomposition _ _ _ hQ,matrixComp_add,
    flattenUnitColumn_sandwich]
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [submatrix_sandwich]
  rfl

end Minimal
end PolynomialWigner
