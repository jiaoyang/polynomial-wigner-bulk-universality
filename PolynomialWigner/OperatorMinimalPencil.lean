import PolynomialWigner.MinimalPencil
import PolynomialWigner.OperatorFM
import PolynomialWigner.OperatorSchur

/-! The same minimal polynomial pencil evaluated in arbitrary complex algebras. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {R : Type*} [Ring R] [Algebra ℂ R]

@[simp] theorem matrixScalarTensor_add {ι κ : Type*} (M Q : Matrix ι κ ℂ) (x : R) :
    matrixScalarTensor (M + Q) x = matrixScalarTensor M x + matrixScalarTensor Q x := by
  ext i j
  simp [matrixScalarTensor, add_smul]

@[simp] theorem matrixScalarTensor_neg {ι κ : Type*} (M : Matrix ι κ ℂ) (x : R) :
    matrixScalarTensor (-M) x = -matrixScalarTensor M x := by
  ext i j
  simp [matrixScalarTensor]

theorem operator_feedback_polynomial_column {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (N G : Matrix m m R) (B b₀ : Matrix m n R) (c : Matrix n m R)
    (hcb : c * b₀ = 1) (hNb : N * b₀ = 0) (hG : (1 - N) * G = 1) :
    let f : Matrix n n R := 1 - c * G * B
    let U : Matrix m n R := b₀ * f + G * B
    c * U = 1 ∧ (1 - (N + B * c)) * U = b₀ * f := by
  intro f U
  have hnorm : c * U = 1 := by
    dsimp [U]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hcb, Matrix.one_mul]
    dsimp [f]
    simp only [Matrix.mul_assoc, sub_add_cancel]
  refine ⟨hnorm, ?_⟩
  have hb : (1 - N) * b₀ = b₀ := by rw [Matrix.sub_mul, Matrix.one_mul, hNb, sub_zero]
  have he : 1 - (N + B * c) = (1 - N) - B * c := by abel
  rw [he, Matrix.sub_mul, Matrix.mul_assoc, hnorm, Matrix.mul_one]
  dsimp [U]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hb, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  abel

theorem polynomialReciprocal_operator_feedback {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (s : Fin k → R) :
    (∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) (s r)) =
      (∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (s r)) +
        (∑ r, matrixScalarTensor (basisStateColumn B (polynomialMinimalInput p r)) (s r)) *
          matrixScalarTensor (basisOutputRow B (polynomialReciprocalOutput p)) (1 : R) := by
  simp_rw [toMatrix_polynomialReciprocal, matrixScalarTensor_add]
  rw [Finset.sum_add_distrib, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [matrixScalarTensor_mul, mul_one]

theorem polynomialMinimal_operator_transfer {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (s : Fin k → R) :
    1 - matrixScalarTensor (basisOutputRow B (polynomialReciprocalOutput p)) (1 : R) *
      finiteGeometricSum
        (∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (s r))
        (freeDegree p) *
      (∑ r, matrixScalarTensor (basisStateColumn B (polynomialMinimalInput p r)) (s r)) =
    (fun _ _ : Unit => evalStarAlgebra p s + (1 - freeCoefficients p []) • (1 : R)) := by
  have he := polynomialMinimal_algebra_eval p B s
  have hC : basisOutputRow B (polynomialReciprocalOutput p) =
      -basisOutputRow B (polynomialMinimalOutput p) := rfl
  rw [hC, matrixScalarTensor_neg, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
  ext u v
  cases u; cases v
  simp only [Matrix.add_apply, Matrix.one_apply_eq]
  rw [he]
  module

theorem polynomialMinimal_operator_column {k : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1) (s : Fin k → R) :
    let T := ∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (s r)
    let A := ∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) (s r)
    let C := matrixScalarTensor (basisOutputRow B (polynomialReciprocalOutput p)) (1 : R)
    let b := matrixScalarTensor (basisStateColumn B b₀) (1 : R)
    let f : Matrix Unit Unit R := (fun _ _ : Unit => evalStarAlgebra p s + (1 - freeCoefficients p []) • (1 : R))
    let U : Matrix κ Unit R := b * f + finiteGeometricSum T (freeDegree p) *
      (∑ r, matrixScalarTensor (basisStateColumn B (polynomialMinimalInput p r)) (s r))
    C * U = 1 ∧ (1 - A) * U = b * f := by
  intro T A C b f U
  have hcb : C * b = 1 := by
    dsimp only [C, b]
    rw [matrixScalarTensor_mul, basisOutputRow_mul_input B _ b₀ hb, mul_one,
      matrixScalarTensor_one]
  have hNb : T * b = 0 := by
    dsimp only [T, b]
    rw [Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro r _
    rw [matrixScalarTensor_mul, toMatrix_mul_basisStateColumn, hN r,
      basisStateColumn_zero, matrixScalarTensor_zero]
  have hn := matrixScalarTensor_sum_nilpotent _ s (freeDegree p)
    (jointlyNilpotent_toMatrix (polynomialMinimalTuple p) B _ (polynomialMinimalTuple_jointlyNilpotent p))
  have hg : (1 - T) * finiteGeometricSum T (freeDegree p) = 1 :=
    finiteGeometricSum_left_inverse hn
  have hh := operator_feedback_polynomial_column T (finiteGeometricSum T (freeDegree p))
    (∑ r, matrixScalarTensor (basisStateColumn B (polynomialMinimalInput p r)) (s r)) b C hcb hNb hg
  dsimp only at hh
  rw [polynomialMinimal_operator_transfer p B s] at hh
  have hA := polynomialReciprocal_operator_feedback p B s
  change A = T + _ * C at hA
  rw [← hA] at hh
  exact hh

/-- The auxiliary finite geometric inverse exists over every complex algebra. -/
theorem descriptorAuxiliaryTuple_operator_inverse {ι κ V : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module ℂ V]
    (N : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hb : c b = 1) (hN : ∀ r, N r b = 0) (n : ℕ) (hn : JointlyNilpotentAt N n)
    (B : Basis κ ℂ (LinearMap.ker c)) (s : ι → R) :
    let T := ∑ r, matrixScalarTensor (LinearMap.toMatrix B B (descriptorAuxiliaryTuple N b c hb r)) (s r)
    (1 - T) * finiteGeometricSum T n = 1 ∧ finiteGeometricSum T n * (1 - T) = 1 := by
  intro T
  have ht : T ^ n = 0 := matrixScalarTensor_sum_nilpotent _ s n
    (jointlyNilpotent_toMatrix _ B n (descriptorAuxiliaryTuple_jointlyNilpotent N b c hb hN n hn))
  exact ⟨finiteGeometricSum_left_inverse ht, finiteGeometricSum_right_inverse ht⟩

section Minimal
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

def minimalOperatorPencil (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (z : ℂ) : Matrix (Unit ⊕ κ) (Unit ⊕ κ) R :=
  let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
  let H := descriptorHankelMatrix (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) hr B'
  matrixScalarTensor H (1 : R) *
    (1 - ∑ r, matrixScalarTensor (LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)) (s r)) -
    (z + 1 - freeCoefficients p []) • matrixScalarTensor firstCoordinateProjection (1 : R)

def minimalOperatorAuxiliary (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) : Matrix κ κ R :=
  matrixScalarTensor (descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) hr B) (1 : R) *
    (1 - ∑ r, matrixScalarTensor (LinearMap.toMatrix B B
      (descriptorAuxiliaryTuple (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb r)) (s r))

def minimalOperatorAuxiliaryInverse (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) : Matrix κ κ R :=
  finiteGeometricSum (∑ r, matrixScalarTensor (LinearMap.toMatrix B B
      (descriptorAuxiliaryTuple (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb r)) (s r))
      (freeDegree p) *
    matrixScalarTensor (descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀
      (polynomialReciprocalOutput p) hr B)⁻¹ (1 : R)

theorem polynomialReciprocal_auxiliaryTuple (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1) :
    descriptorAuxiliaryTuple (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb =
      descriptorAuxiliaryTuple (polynomialMinimalTuple p) b₀ (polynomialReciprocalOutput p) hb := by
  funext r
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : polynomialMinimalOutput p x = 0 := by
    have hh := x.property
    change -polynomialMinimalOutput p x = 0 at hh
    exact neg_eq_zero.mp hh
  simp [descriptorAuxiliaryTuple_apply, polynomialReciprocalTuple, feedbackTuple, hx]

theorem minimalOperatorAuxiliary_inverse (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) :
    minimalOperatorAuxiliary p b₀ hb hr B s * minimalOperatorAuxiliaryInverse p b₀ hb hr B s = 1 ∧
      minimalOperatorAuxiliaryInverse p b₀ hb hr B s * minimalOperatorAuxiliary p b₀ hb hr B s = 1 := by
  let D₀ := descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B
  have hd : D₀.det ≠ 0 := descriptorAuxiliaryMetric_det_ne_zero _ _ _ hr ho hb hs B
  have hl : matrixScalarTensor D₀ (1 : R) * matrixScalarTensor D₀⁻¹ (1 : R) = 1 := by
    rw [matrixScalarTensor_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      mul_one, matrixScalarTensor_one]
  have hr' : matrixScalarTensor D₀⁻¹ (1 : R) * matrixScalarTensor D₀ (1 : R) = 1 := by
    rw [matrixScalarTensor_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      mul_one, matrixScalarTensor_one]
  have hi := descriptorAuxiliaryTuple_operator_inverse (polynomialMinimalTuple p) b₀
    (polynomialReciprocalOutput p) hb hN (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p) B s
  dsimp only [minimalOperatorAuxiliary, minimalOperatorAuxiliaryInverse]
  rw [polynomialReciprocal_auxiliaryTuple]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (matrixScalarTensor D₀⁻¹ (1 : R)),
      hi.1, Matrix.one_mul]
    exact hl
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (matrixScalarTensor D₀⁻¹ (1 : R)),
      hr', Matrix.one_mul]
    exact hi.2

theorem minimalOperatorPencil_auxiliary (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) (z : ℂ) :
    (minimalOperatorPencil p b₀ hb hr B s z).toBlocks₂₂ = minimalOperatorAuxiliary p b₀ hb hr B s := by
  unfold minimalOperatorPencil minimalOperatorAuxiliary
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp_rw [matrixScalarTensor_mul, one_mul]
  ext i j
  simp only [Matrix.toBlocks₂₂, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    matrixScalarTensor_apply, firstCoordinateProjection, Sum.inr.injEq, reduceCtorEq,
    false_and, if_false, zero_smul, smul_zero, sub_zero]
  dsimp only [Matrix.of]
  simp_rw [descriptorSchurBasis_auxiliary_coefficient _ _ _ hr hb hs B]
  simp only [descriptorHankelMatrix, descriptorSchurBasis_inr, descriptorAuxiliaryMetric]
  rfl

/-- A normalized column for the actual minimal operator pencil. -/
theorem minimalOperatorPencil_polynomial_column (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) (z : ℂ) :
    ∃ U : Matrix (Unit ⊕ κ) Unit R, U.toRows₁ = 1 ∧
      minimalOperatorPencil p b₀ hb hr B s z * U =
        Matrix.fromRows (fun _ _ : Unit => evalStarAlgebra p s - z • (1 : R)) 0 := by
  let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
  let H := descriptorHankelMatrix (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B'
  let C := matrixScalarTensor (basisOutputRow B' (polynomialReciprocalOutput p)) (1 : R)
  let b := matrixScalarTensor (basisStateColumn B' b₀) (1 : R)
  let T := ∑ r, matrixScalarTensor (LinearMap.toMatrix B' B' (polynomialMinimalTuple p r)) (s r)
  let A := ∑ r, matrixScalarTensor (LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)) (s r)
  let f : Matrix Unit Unit R := fun _ _ => evalStarAlgebra p s + (1 - freeCoefficients p []) • (1 : R)
  let U : Matrix (Unit ⊕ κ) Unit R := b * f + finiteGeometricSum T (freeDegree p) *
    (∑ r, matrixScalarTensor (basisStateColumn B' (polynomialMinimalInput p r)) (s r))
  have hu := polynomialMinimal_operator_column p B' b₀ hN hb s
  change C * U = 1 ∧ (1 - A) * U = b * f at hu
  have hC : C = matrixScalarTensor (firstCoordinateRow (κ := κ)) (1 : R) := by
    dsimp only [C, B']
    rw [descriptorSchurBasis_output]
  let c' := matrixScalarTensor (firstCoordinateRow (κ := κ)).conjTranspose (1 : R)
  have hKb : matrixScalarTensor H (1 : R) * b = c' := by
    dsimp only [H, b, c']
    rw [matrixScalarTensor_mul, descriptorHankelMatrix_mul_input _ _ _ hr hs B', mul_one]
    dsimp only [B']
    rw [descriptorSchurBasis_output]
  have hJ : matrixScalarTensor (firstCoordinateProjection (κ := κ)) (1 : R) = c' * C := by
    rw [hC]
    dsimp only [c']
    rw [matrixScalarTensor_mul, firstCoordinateRow_square, mul_one]
  have hU : U.toRows₁ = 1 := by
    rw [hC] at hu
    have he : matrixScalarTensor (firstCoordinateRow (κ := κ)) (1 : R) * U = U.toRows₁ := by
      ext i j
      cases i; cases j
      simp [Matrix.mul_apply, Fintype.sum_sum_type, matrixScalarTensor, firstCoordinateRow,
        Matrix.toRows₁]
    rw [he] at hu
    exact hu.1
  refine ⟨U, hU, ?_⟩
  change (matrixScalarTensor H (1 : R) * (1 - A) -
    (z + 1 - freeCoefficients p []) • matrixScalarTensor firstCoordinateProjection (1 : R)) * U = _
  rw [hJ, Matrix.sub_mul, Matrix.mul_assoc, hu.2, ← Matrix.mul_assoc, hKb,
    Matrix.smul_mul, Matrix.mul_assoc c' C U, hu.1, Matrix.mul_one]
  have he : c' * f - (z + 1 - freeCoefficients p []) • c' =
      c' * (show Matrix Unit Unit R from fun _ _ => evalStarAlgebra p s - z • (1 : R)) := by
    ext i j
    cases j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_unique, f]
    rw [mul_add, mul_sub, mul_smul_comm, mul_smul_comm]
    simp only [mul_one]
    module
  rw [he]
  ext i j
  rcases i with (_ | i) <;> cases j
  all_goals simp [c', Matrix.mul_apply, matrixScalarTensor, firstCoordinateRow,
    Matrix.conjTranspose_apply, Matrix.fromRows]

def minimalIndexedConstant (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ :=
  descriptorHankelMatrix (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr
    (descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B) +
    (freeCoefficients p [] - 1) • firstCoordinateProjection

def minimalIndexedCoefficient (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (r : Fin k) : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ :=
  let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
  descriptorHankelMatrix (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B' *
    LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)

theorem minimalOperatorPencil_eq_coefficients (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (s : Fin k → R) (z : ℂ) :
    minimalOperatorPencil p b₀ hb hr B s z =
      matrixScalarTensor (minimalIndexedConstant p b₀ hb hr B) (1 : R) -
      z • matrixScalarTensor firstCoordinateProjection (1 : R) -
      ∑ r, matrixScalarTensor (minimalIndexedCoefficient p b₀ hb hr B r) (s r) := by
  unfold minimalOperatorPencil minimalIndexedConstant minimalIndexedCoefficient
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum, matrixScalarTensor_add]
  simp_rw [matrixScalarTensor_mul, one_mul]
  have ht (a : ℂ) (M : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) :
      matrixScalarTensor (a • M) (1 : R) = a • matrixScalarTensor M (1 : R) := by
    ext i j
    simp [matrixScalarTensor, smul_smul]
  rw [ht]
  module

theorem minimalIndexedConstant_hermitian (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    (minimalIndexedConstant p b₀ hb hr B).conjTranspose = minimalIndexedConstant p b₀ hb hr B := by
  have hc : star (freeCoefficients p []) = freeCoefficients p [] := by
    simpa using (hp.coefficient_reverse []).symm
  simp only [minimalIndexedConstant, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    descriptorHankelMatrix_hermitian _ _ _ hr hs, firstCoordinateProjection_hermitian,
    star_sub, star_one, hc]

theorem minimalIndexedCoefficient_hermitian (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (r : Fin k) :
    (minimalIndexedCoefficient p b₀ hb hr B r).conjTranspose = minimalIndexedCoefficient p b₀ hb hr B r :=
  descriptorHankelMatrix_coefficient_hermitian _ _ _ hr hs _ r

variable [StarRing R] [StarModule ℂ R]

theorem matrixScalarTensor_conjTranspose {ι η : Type*} (M : Matrix ι η ℂ) (x : R) :
    (matrixScalarTensor M x).conjTranspose = matrixScalarTensor M.conjTranspose (star x) := by
  ext i j
  simp [matrixScalarTensor, Matrix.conjTranspose_apply, star_smul]

theorem minimalOperatorPencil_reflection (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (hself : ∀ r, star (s r) = s r) (z : ℂ) :
    (minimalOperatorPencil p b₀ hb hr B s z).conjTranspose = minimalOperatorPencil p b₀ hb hr B s (star z) := by
  simp only [minimalOperatorPencil_eq_coefficients, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, matrixScalarTensor_conjTranspose,
    minimalIndexedConstant_hermitian p hp b₀ hb hr hs B,
    minimalIndexedCoefficient_hermitian p b₀ hb hr hs B, firstCoordinateProjection_hermitian,
    star_one, hself]

theorem minimalOperatorAuxiliary_hermitian (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (hself : ∀ r, star (s r) = s r) :
    (minimalOperatorAuxiliary p b₀ hb hr B s).conjTranspose = minimalOperatorAuxiliary p b₀ hb hr B s := by
  have hh := minimalOperatorPencil_reflection p hp b₀ hb hr hs B s hself 0
  rw [star_zero] at hh
  rw [← minimalOperatorPencil_auxiliary p b₀ hb hr hs B s (0 : ℂ)]
  ext i j
  exact congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hh

theorem minimalOperatorAuxiliaryInverse_hermitian (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (hself : ∀ r, star (s r) = s r) :
    (minimalOperatorAuxiliaryInverse p b₀ hb hr B s).conjTranspose = minimalOperatorAuxiliaryInverse p b₀ hb hr B s := by
  let D := minimalOperatorAuxiliary p b₀ hb hr B s
  let Q := minimalOperatorAuxiliaryInverse p b₀ hb hr B s
  have hi := minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B s
  change D * Q = 1 ∧ Q * D = 1 at hi
  have hD : D.conjTranspose = D := minimalOperatorAuxiliary_hermitian p hp b₀ hb hr hs B s hself
  have ht : Q.conjTranspose * D = 1 := by
    have he := congrArg Matrix.conjTranspose hi.1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hD] using he
  change Q.conjTranspose = Q
  calc
    Q.conjTranspose = Q.conjTranspose * (D * Q) := by rw [hi.1, Matrix.mul_one]
    _ = Q := by rw [← Matrix.mul_assoc, ht, Matrix.one_mul]

/-- The polynomial column identifies the Schur complement in a noncommutative ring. -/
theorem operator_schur_eq_of_polynomial_column {m n : Type*}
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

/-- The exact operator Schur complement is the original free polynomial. -/
theorem minimalOperatorPencil_schur (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (hself : ∀ r, star (s r) = s r) :
    let L := minimalOperatorPencil p b₀ hb hr B s 0
    let b := L.toBlocks₂₁
    L.toBlocks₁₁ - b.conjTranspose * minimalOperatorAuxiliaryInverse p b₀ hb hr B s * b =
      (fun _ _ : Unit => evalStarAlgebra p s) := by
  intro L b
  obtain ⟨U, hU, hLU⟩ := minimalOperatorPencil_polynomial_column p b₀ hN hb hr hs B s 0
  simp only [zero_smul, sub_zero] at hLU
  have hherm : L.conjTranspose = L := by
    simpa only [star_zero] using minimalOperatorPencil_reflection p hp b₀ hb hr hs B s hself 0
  have hb' : b.conjTranspose = L.toBlocks₁₂ := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hherm
  rw [hb']
  have hblock : Matrix.fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₁
      (minimalOperatorAuxiliary p b₀ hb hr B s) = L := by
    rw [← minimalOperatorPencil_auxiliary p b₀ hb hr hs B s (0 : ℂ)]
    exact Matrix.fromBlocks_toBlocks L
  apply operator_schur_eq_of_polynomial_column _ _ _ _ _ _ U hU
  · rw [hblock]
    exact hLU
  · exact (minimalOperatorAuxiliary_inverse p b₀ hN hb hr ho hs B s).2

/-- Block form of the same minimal pencil, with a fixed polynomial auxiliary
inverse and all spectral dependence in the physical entry. -/
theorem minimalOperatorPencil_blocks (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (hself : ∀ r, star (s r) = s r) (z : ℂ) :
    let L := minimalOperatorPencil p b₀ hb hr B s 0
    minimalOperatorPencil p b₀ hb hr B s z =
      Matrix.fromBlocks (fun _ _ : Unit => L.toBlocks₁₁ () () - z • (1 : R))
        L.toBlocks₂₁.conjTranspose L.toBlocks₂₁ (minimalOperatorAuxiliary p b₀ hb hr B s) := by
  intro L
  have hshift : minimalOperatorPencil p b₀ hb hr B s z = L -
      z • matrixScalarTensor (firstCoordinateProjection (κ := κ)) (1 : R) := by
    dsimp only [L]
    simp only [minimalOperatorPencil_eq_coefficients, zero_smul, sub_zero]
    abel
  have hherm : L.conjTranspose = L := by
    simpa only [star_zero] using minimalOperatorPencil_reflection p hp b₀ hb hr hs B s hself 0
  have hB : L.toBlocks₂₁.conjTranspose = L.toBlocks₁₂ := by
    ext i j
    exact congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hherm
  have hD : L.toBlocks₂₂ = minimalOperatorAuxiliary p b₀ hb hr B s :=
    minimalOperatorPencil_auxiliary p b₀ hb hr hs B s 0
  rw [hshift, hB, ← hD]
  ext i j
  rcases i with (i | i) <;> rcases j with (j | j)
  all_goals simp [Matrix.sub_apply, Matrix.smul_apply, matrixScalarTensor,
    firstCoordinateProjection, Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- The minimal finite coefficient pencil is exactly the operator pencil after
renumbering its physical direction to zero. -/
theorem polynomialMinimalPencil_operator_evaluation (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (s : Fin k → R) (z : ℂ) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    matrixScalarTensor (P.constant z) (1 : R) - ∑ r, matrixScalarTensor (P.K r) (s r) =
      (minimalOperatorPencil p b₀ hb hr B s z).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  dsimp only
  rw [minimalOperatorPencil_eq_coefficients]
  ext i j
  simp [polynomialMinimalPencil, metricCoordinatePencil, Pencil.constant, distinguished,
    minimalIndexedConstant, minimalIndexedCoefficient, firstCoordinateProjection,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, matrixScalarTensor, sub_smul, smul_smul]
  split_ifs <;> simp [add_smul, sub_smul]

end Minimal

end PolynomialWigner
