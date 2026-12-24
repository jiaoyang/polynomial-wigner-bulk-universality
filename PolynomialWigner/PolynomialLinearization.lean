import PolynomialWigner.Schur
import PolynomialWigner.Regularity
import PolynomialWigner.Reciprocal

/-!
# Constructing polynomial descriptor realizations

This file constructs affine pencils with polynomial inverses by induction on free
polynomials. It does not assume that the input polynomial already has a realization.
-/
noncomputable section
open scoped BigOperators
open Matrix

namespace PolynomialWigner

/-- Constant free polynomials. -/
def IsConstantFree {k : ℕ} (p : NCPolynomial k) : Prop :=
  ∃ c : ℂ, p = algebraMap ℂ (NCPolynomial k) c

/-- The affine subspace of free polynomials. -/
def IsAffineFree {k : ℕ} (p : NCPolynomial k) : Prop :=
  p ∈ Submodule.span ℂ ({1} ∪ Set.range (FreeAlgebra.ι ℂ : Fin k → NCPolynomial k))

@[simp] theorem isConstantFree_zero {k : ℕ} : IsConstantFree (0 : NCPolynomial k) :=
  ⟨0, (map_zero _).symm⟩

@[simp] theorem isConstantFree_one {k : ℕ} : IsConstantFree (1 : NCPolynomial k) :=
  ⟨1, (map_one _).symm⟩

theorem IsConstantFree.add {k : ℕ} {p q : NCPolynomial k}
    (hp : IsConstantFree p) (hq : IsConstantFree q) : IsConstantFree (p + q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a + b, (map_add _ _ _).symm⟩

theorem IsConstantFree.mul {k : ℕ} {p q : NCPolynomial k}
    (hp : IsConstantFree p) (hq : IsConstantFree q) : IsConstantFree (p * q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  exact ⟨a * b, (map_mul _ _ _).symm⟩

theorem IsConstantFree.neg {k : ℕ} {p : NCPolynomial k}
    (hp : IsConstantFree p) : IsConstantFree (-p) := by
  obtain ⟨a, rfl⟩ := hp
  exact ⟨-a, (map_neg _ _).symm⟩

theorem IsConstantFree.affine {k : ℕ} {p : NCPolynomial k}
    (hp : IsConstantFree p) : IsAffineFree p := by
  obtain ⟨a, rfl⟩ := hp
  have h := Submodule.smul_mem
    (Submodule.span ℂ ({1} ∪ Set.range (FreeAlgebra.ι ℂ : Fin k → NCPolynomial k)))
    a (Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton 1)))
  simpa [IsAffineFree, Algebra.smul_def] using h

@[simp] theorem isAffineFree_zero {k : ℕ} : IsAffineFree (0 : NCPolynomial k) :=
  Submodule.zero_mem _

@[simp] theorem isAffineFree_one {k : ℕ} : IsAffineFree (1 : NCPolynomial k) :=
  isConstantFree_one.affine

theorem IsAffineFree.add {k : ℕ} {p q : NCPolynomial k}
    (hp : IsAffineFree p) (hq : IsAffineFree q) : IsAffineFree (p + q) :=
  Submodule.add_mem _ hp hq

theorem IsAffineFree.neg {k : ℕ} {p : NCPolynomial k}
    (hp : IsAffineFree p) : IsAffineFree (-p) := Submodule.neg_mem _ hp

theorem isAffineFree_generator {k : ℕ} (r : Fin k) :
    IsAffineFree (FreeAlgebra.ι ℂ r) :=
  Submodule.subset_span (Set.mem_union_right _ ⟨r, rfl⟩)

private theorem constant_matrix_mul {k ι κ ν} [Fintype κ]
    (A : Matrix ι κ (NCPolynomial k)) (B : Matrix κ ν (NCPolynomial k))
    (hA : ∀ i j, IsConstantFree (A i j)) (hB : ∀ i j, IsConstantFree (B i j)) :
    ∀ i j, IsConstantFree ((A * B) i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) isConstantFree_zero
    (fun l _ => (hA i l).mul (hB l j))

/-- A descriptor with an affine pencil, polynomial two-sided inverse, and
constant external row and column. Its represented polynomial is `u Q v`. -/
structure PolynomialDescriptor {k : ℕ} (p : NCPolynomial k) where
  index : Type
  [finite_index : Fintype index]
  [decidable_index : DecidableEq index]
  D : Matrix index index (NCPolynomial k)
  Q : Matrix index index (NCPolynomial k)
  u : Matrix Unit index (NCPolynomial k)
  v : Matrix index Unit (NCPolynomial k)
  affine : ∀ i j, IsAffineFree (D i j)
  constant_u : ∀ i j, IsConstantFree (u i j)
  constant_v : ∀ i j, IsConstantFree (v i j)
  inverse_left : D * Q = 1
  inverse_right : Q * D = 1
  represents : (u * Q * v) () () = p

attribute [instance] PolynomialDescriptor.finite_index PolynomialDescriptor.decidable_index

namespace PolynomialDescriptor

/-- The constant polynomial has a one-dimensional constant descriptor. -/
def constant {k : ℕ} (c : ℂ) :
    PolynomialDescriptor (algebraMap ℂ (NCPolynomial k) c) where
  index := Unit
  D := 1
  Q := 1
  u := fun _ _ => algebraMap ℂ (NCPolynomial k) c
  v := 1
  affine := by intro i j; simp [Matrix.one_apply]
  constant_u := fun _ _ => ⟨c, rfl⟩
  constant_v := by intro i j; simp [Matrix.one_apply]
  inverse_left := one_mul _
  inverse_right := one_mul _
  represents := by simp

/-- A free generator is represented by the inverse of a two-dimensional
upper-triangular affine pencil. -/
def generator {k : ℕ} (r : Fin k) : PolynomialDescriptor (FreeAlgebra.ι ℂ r) where
  index := Unit ⊕ Unit
  D := Matrix.fromBlocks (1 : Matrix Unit Unit (NCPolynomial k))
    (fun _ _ => -FreeAlgebra.ι ℂ r) 0 1
  Q := Matrix.fromBlocks (1 : Matrix Unit Unit (NCPolynomial k))
    (fun _ _ => FreeAlgebra.ι ℂ r) 0 1
  u := Matrix.fromCols (1 : Matrix Unit Unit (NCPolynomial k)) 0
  v := Matrix.fromRows (0 : Matrix Unit Unit (NCPolynomial k)) 1
  affine := by
    intro i j
    cases i <;> cases j
    · simp [Matrix.fromBlocks, Matrix.one_apply]
    · exact (isAffineFree_generator r).neg
    · exact isAffineFree_zero
    · simp [Matrix.fromBlocks, Matrix.one_apply]
  constant_u := by
    intro i j
    cases j <;> simp [Matrix.fromCols, Matrix.one_apply]
  constant_v := by
    intro i j
    cases i <;> simp [Matrix.fromRows, Matrix.one_apply]
  inverse_left := by
    simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    ext i j
    simp
  inverse_right := by
    simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
    ext i j
    simp
  represents := by
    simp [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

/-- Direct sums give descriptors for sums. -/
def add {k : ℕ} {p q : NCPolynomial k}
    (A : PolynomialDescriptor p) (B : PolynomialDescriptor q) : PolynomialDescriptor (p + q) where
  index := A.index ⊕ B.index
  D := Matrix.fromBlocks A.D 0 0 B.D
  Q := Matrix.fromBlocks A.Q 0 0 B.Q
  u := Matrix.fromCols A.u B.u
  v := Matrix.fromRows A.v B.v
  affine := by
    intro i j
    cases i <;> cases j
    · exact A.affine _ _
    · exact isAffineFree_zero
    · exact isAffineFree_zero
    · exact B.affine _ _
  constant_u := by
    intro i j
    cases j
    · exact A.constant_u _ _
    · exact B.constant_u _ _
  constant_v := by
    intro i j
    cases i
    · exact A.constant_v _ _
    · exact B.constant_v _ _
  inverse_left := by
    simp [Matrix.fromBlocks_multiply, A.inverse_left, B.inverse_left, Matrix.fromBlocks_one]
  inverse_right := by
    simp [Matrix.fromBlocks_multiply, A.inverse_right, B.inverse_right, Matrix.fromBlocks_one]
  represents := by
    simp [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.add_apply, A.represents, B.represents]

/-- An upper triangular coupling gives a descriptor for a product. The
coupling is constant because its factors are the constant external vectors. -/
def mul {k : ℕ} {p q : NCPolynomial k}
    (A : PolynomialDescriptor p) (B : PolynomialDescriptor q) : PolynomialDescriptor (p * q) where
  index := A.index ⊕ B.index
  D := Matrix.fromBlocks A.D (-(A.v * B.u)) 0 B.D
  Q := Matrix.fromBlocks A.Q (A.Q * A.v * B.u * B.Q) 0 B.Q
  u := Matrix.fromCols A.u 0
  v := Matrix.fromRows 0 B.v
  affine := by
    intro i j
    cases i <;> cases j
    · exact A.affine _ _
    · exact ((constant_matrix_mul A.v B.u A.constant_v B.constant_u _ _).neg).affine
    · exact isAffineFree_zero
    · exact B.affine _ _
  constant_u := by
    intro i j
    cases j
    · exact A.constant_u _ _
    · exact isConstantFree_zero
  constant_v := by
    intro i j
    cases i
    · exact isConstantFree_zero
    · exact B.constant_v _ _
  inverse_left := by
    have h : A.D * (A.Q * A.v * B.u * B.Q) = A.v * B.u * B.Q := by
      simp only [← Matrix.mul_assoc, A.inverse_left, Matrix.one_mul]
    simp [Matrix.fromBlocks_multiply, h, A.inverse_left, B.inverse_left,
      Matrix.fromBlocks_one]
  inverse_right := by
    have h : A.Q * A.v * B.u * B.Q * B.D = A.Q * (A.v * B.u) := by
      simp only [Matrix.mul_assoc, B.inverse_right, Matrix.mul_one]
    simp [Matrix.fromBlocks_multiply, h, A.inverse_right, B.inverse_right,
      Matrix.fromBlocks_one]
  represents := by
    simp only [Matrix.fromCols_mul_fromBlocks, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.fromCols_mul_fromRows]
    have he : A.u * (A.Q * A.v * B.u * B.Q) * B.v =
        (A.u * A.Q * A.v) * (B.u * B.Q * B.v) := by
      simp only [Matrix.mul_assoc]
    rw [he]
    simp [Matrix.mul_apply, A.represents, B.represents]

end PolynomialDescriptor

/-- Every free polynomial admits an affine descriptor with an actual
polynomial two-sided inverse and constant input and output vectors. -/
theorem exists_polynomialDescriptor {k : ℕ} (p : NCPolynomial k) :
    Nonempty (PolynomialDescriptor p) := by
  induction p using FreeAlgebra.induction with
  | grade0 c => exact ⟨PolynomialDescriptor.constant c⟩
  | grade1 r => exact ⟨PolynomialDescriptor.generator r⟩
  | mul p q hp hq =>
    exact ⟨PolynomialDescriptor.mul (Classical.choice hp) (Classical.choice hq)⟩
  | add p q hp hq =>
    exact ⟨PolynomialDescriptor.add (Classical.choice hp) (Classical.choice hq)⟩

/-- Evaluate a polynomial matrix at a finite matrix tuple, flattening the
internal and physical coordinates. -/
def evalPolynomialMatrix {k N : ℕ} {ι κ : Type*}
    (A : Matrix ι κ (NCPolynomial k)) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (ι × Fin N) (κ × Fin N) ℂ :=
  fun i j => evalMatrix (A i.1 j.1) X i.2 j.2

@[simp] theorem evalPolynomialMatrix_zero {k N : ℕ} {ι κ : Type*}
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix (0 : Matrix ι κ (NCPolynomial k)) X = 0 := by
  ext i j
  simp [evalPolynomialMatrix, evalMatrix]

@[simp] theorem evalPolynomialMatrix_one {k N : ℕ} {ι : Type*} [DecidableEq ι]
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix (1 : Matrix ι ι (NCPolynomial k)) X = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [evalPolynomialMatrix, evalMatrix, Matrix.one_apply]
  · simp [evalPolynomialMatrix, evalMatrix, Matrix.one_apply, hij]

theorem evalPolynomialMatrix_mul {k N : ℕ} {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ (NCPolynomial k)) (B : Matrix κ ν (NCPolynomial k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix (A * B) X = evalPolynomialMatrix A X * evalPolynomialMatrix B X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [evalPolynomialMatrix, evalMatrix, Matrix.mul_apply, map_sum,
    Matrix.sum_apply, Fintype.sum_prod_type]

/-- The polynomial auxiliary inverse remains a genuine inverse at every
matrix substitution, with no spectral restrictions. -/
theorem PolynomialDescriptor.evaluated_inverse {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix A.D X * evalPolynomialMatrix A.Q X = 1 ∧
      evalPolynomialMatrix A.Q X * evalPolynomialMatrix A.D X = 1 := by
  constructor
  · rw [← evalPolynomialMatrix_mul, A.inverse_left, evalPolynomialMatrix_one]
  · rw [← evalPolynomialMatrix_mul, A.inverse_right, evalPolynomialMatrix_one]

/-- The affine condition gives actual constant and linear coefficient arrays. -/
theorem IsAffineFree.exists_coefficients {k : ℕ} {p : NCPolynomial k}
    (hp : IsAffineFree p) :
    ∃ c : ℂ, ∃ a : Fin k → ℂ,
      p = algebraMap ℂ (NCPolynomial k) c + ∑ r, a r • FreeAlgebra.ι ℂ r := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    rcases hp with hp | ⟨r, rfl⟩
    · rcases hp with rfl
      exact ⟨1, fun _ => 0, by simp⟩
    · refine ⟨0, fun j => if j = r then 1 else 0, ?_⟩
      simp
  | zero => exact ⟨0, fun _ => 0, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨c, a, rfl⟩ := hp
    obtain ⟨d, b, rfl⟩ := hq
    refine ⟨c + d, fun r => a r + b r, ?_⟩
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    abel
  | smul z p _ hp =>
    obtain ⟨c, a, rfl⟩ := hp
    refine ⟨z * c, fun r => z * a r, ?_⟩
    simp [smul_add, Finset.smul_sum, smul_smul, Algebra.smul_def, map_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- Constant matrices amplified to the physical matrix dimension. -/
def constantAmplification {ι κ : Type*} (A : Matrix ι κ ℂ) (N : ℕ) :
    Matrix (ι × Fin N) (κ × Fin N) ℂ :=
  fun i j => A i.1 j.1 * (if i.2 = j.2 then 1 else 0)

/-- Evaluating a genuinely affine coefficient array at a matrix tuple. -/
def affineMatrixEvaluation {k N : ℕ} {ι κ : Type*}
    (D₀ : Matrix ι κ ℂ) (D : Fin k → Matrix ι κ ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (ι × Fin N) (κ × Fin N) ℂ :=
  constantAmplification D₀ N + ∑ r, Matrix.of (fun (i : ι × Fin N) (j : κ × Fin N) =>
    D r i.1 j.1 * X r i.2 j.2)

theorem evalMatrix_affine {k N : ℕ} (c : ℂ) (a : Fin k → ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalMatrix (algebraMap ℂ (NCPolynomial k) c + ∑ r, a r • FreeAlgebra.ι ℂ r) X =
      c • (1 : Matrix (Fin N) (Fin N) ℂ) + ∑ r, a r • X r := by
  simp [evalMatrix, Algebra.algebraMap_eq_smul_one]

namespace PolynomialDescriptor

def constantPencil {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Matrix A.index A.index ℂ :=
  fun i j => (A.affine i j).exists_coefficients.choose

def linearPencil {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Fin k → Matrix A.index A.index ℂ :=
  fun r i j => (A.affine i j).exists_coefficients.choose_spec.choose r

def constantRow {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Matrix Unit A.index ℂ := fun i j => (A.constant_u i j).choose

def constantColumn {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Matrix A.index Unit ℂ := fun i j => (A.constant_v i j).choose

theorem evaluated_pencil {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix A.D X = affineMatrixEvaluation A.constantPencil A.linearPencil X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change evalMatrix (A.D i j) X a b = _
  rw [(A.affine i j).exists_coefficients.choose_spec.choose_spec, evalMatrix_affine]
  simp [affineMatrixEvaluation, constantAmplification, constantPencil, linearPencil,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]

theorem evaluated_row_constant {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix A.u X = constantAmplification A.constantRow N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change evalMatrix (A.u i j) X a b = _
  rw [(A.constant_u i j).choose_spec]
  simp [constantAmplification, constantRow, evalMatrix, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_apply, Matrix.one_apply]

theorem evaluated_column_constant {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix A.v X = constantAmplification A.constantColumn N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change evalMatrix (A.v i j) X a b = _
  rw [(A.constant_v i j).choose_spec]
  simp [constantAmplification, constantColumn, evalMatrix, Algebra.algebraMap_eq_smul_one,
    Matrix.smul_apply, Matrix.one_apply]

def evaluatedRow {k N : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (A.index × Fin N) ℂ :=
  fun i j => evalPolynomialMatrix A.u X ((), i) j

def evaluatedColumn {k N : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Matrix (A.index × Fin N) (Fin N) ℂ :=
  fun i j => evalPolynomialMatrix A.v X i ((), j)

theorem evaluated_representation {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    A.evaluatedRow X * evalPolynomialMatrix A.Q X * A.evaluatedColumn X = evalMatrix p X := by
  ext i j
  conv_rhs => rw [← A.represents]
  change _ = evalPolynomialMatrix (A.u * A.Q * A.v) X ((), i) ((), j)
  rw [evalPolynomialMatrix_mul, evalPolynomialMatrix_mul]
  rfl

end PolynomialDescriptor

/-- Hermitian doubling of an invertible affine descriptor. -/
def doubledAuxiliary {ι : Type*} (D : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 (-D.conjTranspose) (-D) 0

def doubledAuxiliaryInverse {ι : Type*} (Q : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks 0 (-Q) (-Q.conjTranspose) 0

/-- The factor one half implements the Hermitian part without a square root. -/
def doubledColumn {ι κ : Type*} (u : Matrix κ ι ℂ) (v : Matrix ι κ ℂ) :
    Matrix (ι ⊕ ι) κ ℂ :=
  Matrix.fromRows ((1 / 2 : ℂ) • u.conjTranspose) v

theorem doubledAuxiliary_hermitian {ι : Type*} (D : Matrix ι ι ℂ) :
    (doubledAuxiliary D).conjTranspose = doubledAuxiliary D := by
  simp [doubledAuxiliary, Matrix.fromBlocks_conjTranspose]

theorem doubledAuxiliary_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D Q : Matrix ι ι ℂ) (hDQ : D * Q = 1) (hQD : Q * D = 1) :
    doubledAuxiliary D * doubledAuxiliaryInverse Q = 1 ∧
      doubledAuxiliaryInverse Q * doubledAuxiliary D = 1 := by
  have hDQ' : Q.conjTranspose * D.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hDQ, Matrix.conjTranspose_one]
  have hQD' : D.conjTranspose * Q.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hQD, Matrix.conjTranspose_one]
  constructor <;>
    simp [doubledAuxiliary, doubledAuxiliaryInverse, Matrix.fromBlocks_multiply,
      hDQ, hQD, hDQ', hQD', Matrix.fromBlocks_one]

/-- Doubling represents precisely the Hermitian part of the original descriptor. -/
theorem doubledColumn_quadratic {ι κ : Type*} [Fintype ι]
    (u : Matrix κ ι ℂ) (Q : Matrix ι ι ℂ) (v : Matrix ι κ ℂ) :
    -(doubledColumn u v).conjTranspose * doubledAuxiliaryInverse Q * doubledColumn u v =
      (1 / 2 : ℂ) • (u * Q * v + (u * Q * v).conjTranspose) := by
  simp only [doubledColumn, doubledAuxiliaryInverse,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    map_div₀, star_one, star_ofNat, Matrix.neg_mul]
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul]
  rw [smul_add]
  simp only [← Matrix.mul_assoc]
  simp only [star_div₀, star_one, star_ofNat, Matrix.neg_mul, Matrix.smul_mul, smul_neg]
  module

/-- At every Hermitian substitution the doubled auxiliary block is invertible
and its Schur complement is exactly the given self-adjoint polynomial. -/
theorem PolynomialDescriptor.selfAdjoint_schur {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r) :
    let D := doubledAuxiliary (evalPolynomialMatrix A.D X)
    let b := doubledColumn (A.evaluatedRow X) (A.evaluatedColumn X)
    D.conjTranspose = D ∧ D.det ≠ 0 ∧
      schurComplement (0 : Matrix (Fin N) (Fin N) ℂ) b D = evalMatrix p X := by
  dsimp only
  have hi := A.evaluated_inverse X
  have hd := doubledAuxiliary_inverse _ _ hi.1 hi.2
  refine ⟨doubledAuxiliary_hermitian _, Matrix.det_ne_zero_of_right_inverse hd.1, ?_⟩
  rw [schurComplement, zero_sub, Matrix.inv_eq_right_inv hd.1]
  have hquad := doubledColumn_quadratic (A.evaluatedRow X)
    (evalPolynomialMatrix A.Q X) (A.evaluatedColumn X)
  rw [A.evaluated_representation, hp N X hX] at hquad
  simp only [Matrix.neg_mul] at hquad
  rw [hquad, ← two_smul ℂ, smul_smul]
  norm_num

/-- Index convention separating the distinguished physical block from the
auxiliary blocks, before choosing an enumeration by `Fin`. -/
def splitLinearizationIndex (ι : Type*) (N : ℕ) :
    ((Unit ⊕ (ι ⊕ ι)) × Fin N) ≃ (Fin N ⊕ ((ι × Fin N) ⊕ (ι × Fin N))) where
  toFun
    | (.inl _, a) => .inl a
    | (.inr (.inl i), a) => .inr (.inl (i, a))
    | (.inr (.inr i), a) => .inr (.inr (i, a))
  invFun
    | .inl a => (.inl (), a)
    | .inr (.inl (i, a)) => (.inr (.inl i), a)
    | .inr (.inr (i, a)) => (.inr (.inr i), a)
  left_inv := by rintro ⟨(_ | (_ | _)), _⟩ <;> rfl
  right_inv := by rintro (_ | ((_ | _))) <;> rfl

namespace PolynomialDescriptor

def indexedConstant {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) ℂ :=
  let b := doubledColumn A.constantRow A.constantColumn
  Matrix.fromBlocks 0 b.conjTranspose b (doubledAuxiliary A.constantPencil)

def indexedCoefficient {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p)
    (r : Fin k) : Matrix (Unit ⊕ (A.index ⊕ A.index)) (Unit ⊕ (A.index ⊕ A.index)) ℂ :=
  Matrix.fromBlocks 0 0 0 (-doubledAuxiliary (A.linearPencil r))

theorem indexedConstant_hermitian {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) : A.indexedConstant.conjTranspose = A.indexedConstant := by
  simp [indexedConstant, Matrix.fromBlocks_conjTranspose, doubledAuxiliary_hermitian]

theorem indexedCoefficient_hermitian {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (r : Fin k) :
    (A.indexedCoefficient r).conjTranspose = A.indexedCoefficient r := by
  simp [indexedCoefficient, Matrix.fromBlocks_conjTranspose, doubledAuxiliary_hermitian]

def indexedEvaluation {k N : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p)
    (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix ((Unit ⊕ (A.index ⊕ A.index)) × Fin N)
      ((Unit ⊕ (A.index ⊕ A.index)) × Fin N) ℂ :=
  fun i j =>
    (A.indexedConstant i.1 j.1 - z * (if i.1 = Sum.inl () ∧ j.1 = Sum.inl () then 1 else 0)) *
      (if i.2 = j.2 then 1 else 0) -
    ∑ r, A.indexedCoefficient r i.1 j.1 * X r i.2 j.2

def evaluatedSchurPencil {k N : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p)
    (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ ((A.index × Fin N) ⊕ (A.index × Fin N)))
      (Fin N ⊕ ((A.index × Fin N) ⊕ (A.index × Fin N))) ℂ :=
  let b := doubledColumn (A.evaluatedRow X) (A.evaluatedColumn X)
  Matrix.fromBlocks (-z • (1 : Matrix (Fin N) (Fin N) ℂ)) b.conjTranspose b
    (doubledAuxiliary (evalPolynomialMatrix A.D X))

/-- The constructed Schur matrix is the evaluation of fixed Hermitian linear
pencil coefficients, independent of the physical dimension. -/
theorem indexedEvaluation_eq_schur {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) :
    A.indexedEvaluation z X = (A.evaluatedSchurPencil z X).submatrix
      (splitLinearizationIndex A.index N) (splitLinearizationIndex A.index N) := by
  have hxe (r : Fin k) (a b : Fin N) : star (X r b a) = X r a b :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M a b) (hX r)
  have hu (a : Fin N) (i : A.index) (b : Fin N) :
      A.evaluatedRow X a (i, b) = A.constantRow () i * (if a = b then 1 else 0) := by
    change evalPolynomialMatrix A.u X ((), a) (i, b) = _
    rw [A.evaluated_row_constant]
    rfl
  have hv (i : A.index) (a b : Fin N) :
      A.evaluatedColumn X (i, a) b = A.constantColumn i () * (if a = b then 1 else 0) := by
    change evalPolynomialMatrix A.v X (i, a) ((), b) = _
    rw [A.evaluated_column_constant]
    rfl
  have hd (i j : A.index) (a b : Fin N) :
      evalPolynomialMatrix A.D X (i, a) (j, b) =
      A.constantPencil i j * (if a = b then 1 else 0) +
        ∑ r, A.linearPencil r i j * X r a b := by
    rw [A.evaluated_pencil]
    simp [affineMatrixEvaluation, constantAmplification, Matrix.sum_apply]
  ext ⟨i, a⟩ ⟨j, b⟩
  rcases i with _ | (i | i) <;> rcases j with _ | (j | j)
  all_goals simp [indexedEvaluation, indexedConstant, indexedCoefficient,
    evaluatedSchurPencil, doubledColumn, doubledAuxiliary, splitLinearizationIndex,
    Matrix.fromBlocks, Matrix.fromRows, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.submatrix_apply, hu, hv, hd, hxe, star_div₀, StarMul.star_mul,
    star_sum, eq_comm, mul_add, Finset.mul_sum]
  all_goals split_ifs <;> simp_all <;> simp only [mul_comm] <;> ring

end PolynomialDescriptor

/-- Enumerate a finite auxiliary index while keeping the distinguished block at zero. -/
def distinguishedIndexEquiv (ι : Type*) [Fintype ι] :
    (Unit ⊕ ι) ≃ Fin (Fintype.card ι + 1) where
  toFun
    | .inl _ => 0
    | .inr i => (Fintype.equivFin ι i).succ
  invFun := Fin.cases (.inl ()) (fun j => .inr ((Fintype.equivFin ι).symm j))
  left_inv := by
    rintro (_ | i)
    · rfl
    · simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

@[simp] theorem distinguishedIndexEquiv_symm_zero (ι : Type*) [Fintype ι] :
    (distinguishedIndexEquiv ι).symm 0 = Sum.inl () := rfl

@[simp] theorem distinguishedIndexEquiv_symm_eq_zero (ι : Type*) [Fintype ι]
    (i : Fin (Fintype.card ι + 1)) :
    (distinguishedIndexEquiv ι).symm i = Sum.inl () ↔ i = 0 := by
  rw [Equiv.symm_apply_eq]
  rfl

namespace PolynomialDescriptor

/-- The fixed self-adjoint pencil obtained from the constructive descriptor. -/
def pencil {k : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    Pencil k (Fintype.card (A.index ⊕ A.index)) where
  K₀ := A.indexedConstant.submatrix
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
  K r := (A.indexedCoefficient r).submatrix
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
    (distinguishedIndexEquiv (A.index ⊕ A.index)).symm
  hermitian₀ := by rw [Matrix.conjTranspose_submatrix, A.indexedConstant_hermitian]
  hermitian r := by rw [Matrix.conjTranspose_submatrix, A.indexedCoefficient_hermitian]

def physicalIndexEquiv {k N : ℕ} {p : NCPolynomial k} (A : PolynomialDescriptor p) :
    (Fin (Fintype.card (A.index ⊕ A.index) + 1) × Fin N) ≃
      (Fin N ⊕ ((A.index × Fin N) ⊕ (A.index × Fin N))) :=
  (Equiv.prodCongr (distinguishedIndexEquiv (A.index ⊕ A.index)).symm (Equiv.refl _)).trans
    (splitLinearizationIndex A.index N)

@[simp] theorem physicalIndexEquiv_zero {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (i : Fin N) : A.physicalIndexEquiv (0, i) = Sum.inl i := rfl

theorem pencil_evaluate_eq_indexed {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    A.pencil.evaluate z X = (A.indexedEvaluation z X).submatrix
      (Equiv.prodCongr (distinguishedIndexEquiv (A.index ⊕ A.index)).symm (Equiv.refl _))
      (Equiv.prodCongr (distinguishedIndexEquiv (A.index ⊕ A.index)).symm (Equiv.refl _)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [pencil, Pencil.evaluate, Pencil.constant, distinguished, indexedEvaluation,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]

theorem pencil_evaluate_eq_schur {k N : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) :
    A.pencil.evaluate z X = (A.evaluatedSchurPencil z X).submatrix
      A.physicalIndexEquiv A.physicalIndexEquiv := by
  rw [A.pencil_evaluate_eq_indexed, A.indexedEvaluation_eq_schur z X hX]
  rfl

/-- The constructed fixed Hermitian pencil satisfies the exact Schur realization
predicate used by the main theorem. Neither existence nor its resolvent identity
is assumed. -/
theorem pencil_realizes {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) : A.pencil.Realizes p := by
  intro N X z hX hz
  let D := doubledAuxiliary (evalPolynomialMatrix A.D X)
  let b := doubledColumn (A.evaluatedRow X) (A.evaluatedColumn X)
  obtain ⟨hD, hDdet, hschur⟩ := A.selfAdjoint_schur hp X hX
  change D.conjTranspose = D at hD
  change D.det ≠ 0 at hDdet
  change schurComplement (0 : Matrix (Fin N) (Fin N) ℂ) b D = evalMatrix p X at hschur
  have hfull := schur_pencil_det_ne_zero (0 : Matrix (Fin N) (Fin N) ℂ) b D
    (by simp) hD hDdet z hz
  have hSdet : (schurComplement (0 - z • 1) b D).det ≠ 0 := by
    rw [schurComplement_shift, hschur]
    exact hermitian_shift_det_ne_zero _ (hp N X hX) z hz
  have hfirst := schur_inverse_first_block (0 - z • 1) b D hD hDdet hSdet
  rw [schurComplement_shift, hschur] at hfirst
  constructor
  · rw [A.pencil_evaluate_eq_schur z X hX, Matrix.det_submatrix_equiv_self]
    simpa only [evaluatedSchurPencil, zero_sub, neg_smul] using hfull
  · intro i j
    rw [A.pencil_evaluate_eq_schur z X hX, Matrix.inv_submatrix_equiv]
    change (A.evaluatedSchurPencil z X)⁻¹ (Sum.inl i) (Sum.inl j) = _
    have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hfirst
    simpa only [evaluatedSchurPencil, Matrix.toBlocks₁₁, zero_sub, neg_smul] using he

end PolynomialDescriptor

/-- Every self-adjoint free polynomial has a fixed finite Hermitian Schur
linearization, uniformly over all matrix sizes and all nonreal spectral parameters. -/
theorem exists_selfAdjoint_linearization {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) : ∃ d : ℕ, ∃ L : Pencil k d, L.Realizes p := by
  obtain ⟨A⟩ := exists_polynomialDescriptor p
  exact ⟨_, A.pencil, A.pencil_realizes hp⟩

end PolynomialWigner
