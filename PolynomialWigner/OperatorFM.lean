import PolynomialWigner.MinimalSchurAssembly
import PolynomialWigner.OperatorPolynomialLinearization

/-! Finite geometric realizations evaluated in arbitrary complex algebras. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- A scalar matrix tensored with one element of a possibly noncommutative algebra. -/
def matrixScalarTensor {ι κ : Type*} (M : Matrix ι κ ℂ) (x : R) : Matrix ι κ R :=
  fun i j => M i j • x

@[simp] theorem matrixScalarTensor_apply {ι κ : Type*} (M : Matrix ι κ ℂ) (x : R) (i : ι) (j : κ) :
    matrixScalarTensor M x i j = M i j • x := rfl

theorem matrixScalarTensor_mul {ι κ η : Type*} [Fintype κ]
    (M : Matrix ι κ ℂ) (Q : Matrix κ η ℂ) (x y : R) :
    matrixScalarTensor M x * matrixScalarTensor Q y = matrixScalarTensor (M * Q) (x * y) := by
  ext i j
  simp only [Matrix.mul_apply, matrixScalarTensor_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

@[simp] theorem matrixScalarTensor_one {ι : Type*} [DecidableEq ι] :
    matrixScalarTensor (1 : Matrix ι ι ℂ) (1 : R) = 1 := by
  ext i j
  simp [matrixScalarTensor, Matrix.one_apply]

@[simp] theorem matrixScalarTensor_zero {ι κ : Type*} (x : R) :
    matrixScalarTensor (0 : Matrix ι κ ℂ) x = 0 := by
  ext i j
  simp [matrixScalarTensor]

theorem wordProduct_matrixScalarTensor {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : α → Matrix κ κ ℂ) (s : α → R) (w : List α) :
    wordProduct (fun r => matrixScalarTensor (A r) (s r)) w =
      matrixScalarTensor (wordProduct A w) (wordProduct s w) := by
  induction w with
  | nil => simp [wordProduct]
  | cons r w ih =>
    simp only [wordProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, matrixScalarTensor_mul]

/-- Joint nilpotency survives arbitrary noncommuting algebra substitutions. -/
theorem matrixScalarTensor_sum_nilpotent {α κ : Type*} [Fintype α]
    [Fintype κ] [DecidableEq κ] (A : α → Matrix κ κ ℂ) (s : α → R) (n : ℕ)
    (hn : JointlyNilpotentAt A n) : (∑ r, matrixScalarTensor (A r) (s r)) ^ n = 0 := by
  rw [sum_pow_eq_ordered_words]
  apply Finset.sum_eq_zero
  intro w _
  rw [wordProduct_matrixScalarTensor, hn _ (by simp), matrixScalarTensor_zero]

def homogeneousAlgebraEvaluation {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) (n : ℕ) : R :=
  ∑ v : Fin n → Fin k, freeCoefficients p (List.ofFn v) • wordProduct s (List.ofFn v)

theorem evalStarAlgebra_eq_sum_homogeneous {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) :
    evalStarAlgebra p s = ∑ n ∈ Finset.range (freeDegree p + 1), homogeneousAlgebraEvaluation p s n := by
  rw [evalStarAlgebra_eq_sum_coefficients]
  exact freeCoefficient_sum_by_length p (wordProduct s)

theorem homogeneousAlgebraEvaluation_zero {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) :
    homogeneousAlgebraEvaluation p s 0 = freeCoefficients p [] • 1 := by
  simp [homogeneousAlgebraEvaluation, wordProduct]

theorem homogeneousAlgebraEvaluation_succ {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) (n : ℕ) :
    homogeneousAlgebraEvaluation p s (n + 1) =
      ∑ v : Fin n → Fin k, ∑ r : Fin k,
        freeCoefficients p (List.ofFn v ++ [r]) • (wordProduct s (List.ofFn v) * s r) := by
  classical
  unfold homogeneousAlgebraEvaluation
  trans ∑ v : (Fin n → Fin k) × Fin k,
    freeCoefficients p (List.ofFn v.1 ++ [v.2]) • (wordProduct s (List.ofFn v.1) * s v.2)
  · apply Fintype.sum_equiv (finWordSnocEquiv (Fin k) n)
    intro w
    conv_lhs => rw [List.ofFn_succ' w]
    simp [finWordSnocEquiv, wordProduct, List.map_append, List.prod_append]
  · rw [Fintype.sum_prod_type]

theorem evalStarAlgebra_eq_constant_add_homogeneous {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) :
    evalStarAlgebra p s = freeCoefficients p [] • 1 +
      ∑ n ∈ Finset.range (freeDegree p), homogeneousAlgebraEvaluation p s (n + 1) := by
  rw [evalStarAlgebra_eq_sum_homogeneous, Finset.sum_range_succ', homogeneousAlgebraEvaluation_zero]
  exact add_comm _ _

/-- Homogeneous transfer identity over an arbitrary complex algebra. -/
theorem algebraFM_homogeneous {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (A : Fin k → Matrix κ κ ℂ)
    (b : Fin k → Matrix κ Unit ℂ) (c : Matrix Unit κ ℂ)
    (hc : ∀ (w : List (Fin k)) (r : Fin k),
      (c * wordProduct A w * b r) () () = freeCoefficients p (w ++ [r]))
    (s : Fin k → R) (n : ℕ) :
    (matrixScalarTensor c (1 : R) * (∑ r, matrixScalarTensor (A r) (s r)) ^ n *
      (∑ r, matrixScalarTensor (b r) (s r))) () () = homogeneousAlgebraEvaluation p s (n + 1) := by
  classical
  rw [sum_pow_eq_ordered_words, homogeneousAlgebraEvaluation_succ]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro r _
  rw [wordProduct_matrixScalarTensor, matrixScalarTensor_mul, matrixScalarTensor_mul,
    one_mul, matrixScalarTensor_apply, hc]

/-- A finite FM realization evaluates to the represented free polynomial in
every complex algebra, including bounded operators. -/
theorem algebraFM_eval_eq {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (A : Fin k → Matrix κ κ ℂ)
    (b : Fin k → Matrix κ Unit ℂ) (c : Matrix Unit κ ℂ)
    (hc : ∀ (w : List (Fin k)) (r : Fin k),
      (c * wordProduct A w * b r) () () = freeCoefficients p (w ++ [r]))
    (s : Fin k → R) :
    evalStarAlgebra p s = freeCoefficients p [] • (1 : R) +
      (matrixScalarTensor c (1 : R) *
        finiteGeometricSum (∑ r, matrixScalarTensor (A r) (s r)) (freeDegree p) *
        (∑ r, matrixScalarTensor (b r) (s r))) () () := by
  rw [evalStarAlgebra_eq_constant_add_homogeneous]
  congr 1
  let T := ∑ r, matrixScalarTensor (A r) (s r)
  have he : matrixScalarTensor c (1 : R) * finiteGeometricSum T (freeDegree p) =
      ∑ n ∈ Finset.range (freeDegree p), matrixScalarTensor c (1 : R) * T ^ n := by
    rw [finiteGeometricSum, Matrix.mul_sum]
  rw [he, Matrix.sum_mul, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  exact (algebraFM_homogeneous p A b c hc s n).symm

theorem polynomialMinimal_algebra_eval {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (B : Basis κ ℂ (PolynomialMinimalState p)) (s : Fin k → R) :
    evalStarAlgebra p s = freeCoefficients p [] • (1 : R) +
      (matrixScalarTensor (basisOutputRow B (polynomialMinimalOutput p)) (1 : R) *
        finiteGeometricSum
          (∑ r, matrixScalarTensor (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (s r))
          (freeDegree p) *
        (∑ r, matrixScalarTensor (basisStateColumn B (polynomialMinimalInput p r)) (s r))) () () := by
  apply algebraFM_eval_eq
  intro w r
  rw [wordProduct_toMatrix, Matrix.mul_assoc, toMatrix_mul_basisStateColumn,
    basisOutputRow_mul_basisStateColumn, polynomialMinimal_coefficient]

end PolynomialWigner
