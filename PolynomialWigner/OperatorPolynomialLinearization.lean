import PolynomialWigner.PolynomialLinearization
import PolynomialWigner.CoefficientSymmetry

/-! Polynomial Schur linearization over arbitrary complex star algebras,
including bounded operators on the full Fock space. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {R : Type*} [Ring R] [Algebra ℂ R]

def evalStarAlgebra {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) : R := FreeAlgebra.lift ℂ s p

theorem evalStarAlgebra_eq_sum_coefficients {k : ℕ} (p : NCPolynomial k) (s : Fin k → R) :
    evalStarAlgebra p s = ∑ w ∈ (freeCoefficients p).support,
      freeCoefficients p w • (w.map s).prod := by
  conv_lhs => rw [freePolynomial_eq_sum_coefficients p]
  simp [evalStarAlgebra, freeWordMonomial, map_list_prod, List.map_map, Function.comp_def]

variable [StarRing R] [StarModule ℂ R]

theorem star_wordProduct {k : ℕ} (s : Fin k → R) (hs : ∀ r, star (s r) = s r)
    (w : List (Fin k)) : star ((w.map s).prod) = (w.reverse.map s).prod := by
  induction w with
  | nil => simp
  | cons r w ih => simp [List.reverse_cons, List.map_append, List.prod_append, star_mul, ih, hs]

/-- Operational self-adjointness at finite matrices implies self-adjointness
at substitutions in every complex star algebra. -/
theorem SelfAdjointPolynomial.evalStarAlgebra {k : ℕ} {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) (s : Fin k → R) (hs : ∀ r, star (s r) = s r) :
    star (evalStarAlgebra p s) = evalStarAlgebra p s := by
  classical
  rw [evalStarAlgebra_eq_sum_coefficients, star_sum]
  apply Finset.sum_bij (fun w _ => w.reverse)
  · intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have he := hp.coefficient_reverse w
    rw [hz, star_zero] at he
    exact Finsupp.mem_support_iff.mp hw he
  · intro w hw v hv he
    exact List.reverse_injective he
  · intro w hw
    refine ⟨w.reverse, ?_, by simp⟩
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have he := hp.coefficient_reverse w
    rw [hz, star_zero] at he
    exact Finsupp.mem_support_iff.mp hw he
  · intro w hw
    rw [star_smul, star_wordProduct s hs]
    have he : star (freeCoefficients p w) = freeCoefficients p w.reverse := by
      rw [hp.coefficient_reverse w, star_star]
    rw [he]

/-- Entrywise evaluation of a polynomial matrix over an arbitrary algebra. -/
def evalAlgebraMatrix {k : ℕ} {ι κ : Type*} (M : Matrix ι κ (NCPolynomial k))
    (s : Fin k → R) : Matrix ι κ R := M.map (FreeAlgebra.lift ℂ s)

theorem evalAlgebraMatrix_mul {k : ℕ} {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ (NCPolynomial k)) (B : Matrix κ η (NCPolynomial k)) (s : Fin k → R) :
    evalAlgebraMatrix (A * B) s = evalAlgebraMatrix A s * evalAlgebraMatrix B s := by
  exact Matrix.map_mul

@[simp] theorem evalAlgebraMatrix_one {k : ℕ} {ι : Type*} [DecidableEq ι] (s : Fin k → R) :
    evalAlgebraMatrix (1 : Matrix ι ι (NCPolynomial k)) s = 1 := by
  simp [evalAlgebraMatrix]

/-- The polynomial auxiliary inverse remains a two-sided inverse after every
operator-algebra substitution. -/
theorem PolynomialDescriptor.operator_inverse {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) :
    evalAlgebraMatrix A.D s * evalAlgebraMatrix A.Q s = 1 ∧
      evalAlgebraMatrix A.Q s * evalAlgebraMatrix A.D s = 1 := by
  constructor
  · rw [← evalAlgebraMatrix_mul, A.inverse_left, evalAlgebraMatrix_one]
  · rw [← evalAlgebraMatrix_mul, A.inverse_right, evalAlgebraMatrix_one]

theorem PolynomialDescriptor.operator_representation {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) :
    (evalAlgebraMatrix A.u s * evalAlgebraMatrix A.Q s * evalAlgebraMatrix A.v s) () () =
      evalStarAlgebra p s := by
  rw [← evalAlgebraMatrix_mul, ← evalAlgebraMatrix_mul]
  change (FreeAlgebra.lift ℂ s) ((A.u * A.Q * A.v) () ()) = _
  rw [A.represents]
  rfl

/-- Hermitian doubling over an arbitrary complex star algebra. -/
def operatorDoubledAuxiliary {ι : Type*} (D : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 (-D.conjTranspose) (-D) 0

def operatorDoubledAuxiliaryInverse {ι : Type*} (Q : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 (-Q) (-Q.conjTranspose) 0

def operatorDoubledColumn {ι κ : Type*} (u : Matrix κ ι R) (v : Matrix ι κ R) :
    Matrix (ι ⊕ ι) κ R := Matrix.fromRows ((1 / 2 : ℂ) • u.conjTranspose) v

theorem operatorDoubledAuxiliary_hermitian {ι : Type*} (D : Matrix ι ι R) :
    (operatorDoubledAuxiliary D).conjTranspose = operatorDoubledAuxiliary D := by
  simp [operatorDoubledAuxiliary, Matrix.fromBlocks_conjTranspose]

theorem operatorDoubledAuxiliary_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D Q : Matrix ι ι R) (hDQ : D * Q = 1) (hQD : Q * D = 1) :
    operatorDoubledAuxiliary D * operatorDoubledAuxiliaryInverse Q = 1 ∧
      operatorDoubledAuxiliaryInverse Q * operatorDoubledAuxiliary D = 1 := by
  have hDQ' : Q.conjTranspose * D.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hDQ, Matrix.conjTranspose_one]
  have hQD' : D.conjTranspose * Q.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hQD, Matrix.conjTranspose_one]
  constructor <;>
    simp [operatorDoubledAuxiliary, operatorDoubledAuxiliaryInverse, Matrix.fromBlocks_multiply,
      hDQ, hQD, hDQ', hQD', Matrix.fromBlocks_one]

theorem operatorDoubledColumn_quadratic {ι κ : Type*} [Fintype ι]
    (u : Matrix κ ι R) (Q : Matrix ι ι R) (v : Matrix ι κ R) :
    -(operatorDoubledColumn u v).conjTranspose * operatorDoubledAuxiliaryInverse Q *
      operatorDoubledColumn u v = (1 / 2 : ℂ) • (u * Q * v + (u * Q * v).conjTranspose) := by
  simp only [operatorDoubledColumn, operatorDoubledAuxiliaryInverse,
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

/-- Exact polynomial Schur realization over bounded operators, or over any
other complex star algebra. The auxiliary inverse is explicitly evaluated
from a finite polynomial matrix. -/
theorem PolynomialDescriptor.operator_selfAdjoint_schur {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (hp : SelfAdjointPolynomial p) (s : Fin k → R)
    (hs : ∀ r, star (s r) = s r) :
    let D := operatorDoubledAuxiliary (evalAlgebraMatrix A.D s)
    let Q := operatorDoubledAuxiliaryInverse (evalAlgebraMatrix A.Q s)
    let b := operatorDoubledColumn (evalAlgebraMatrix A.u s) (evalAlgebraMatrix A.v s)
    D.conjTranspose = D ∧ D * Q = 1 ∧ Q * D = 1 ∧
      (-b.conjTranspose * Q * b) () () = evalStarAlgebra p s := by
  dsimp only
  have hi := A.operator_inverse s
  have hd := operatorDoubledAuxiliary_inverse _ _ hi.1 hi.2
  refine ⟨operatorDoubledAuxiliary_hermitian _, hd.1, hd.2, ?_⟩
  rw [operatorDoubledColumn_quadratic]
  have he := A.operator_representation s
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, he]
  rw [hp.evalStarAlgebra s hs, ← two_smul ℂ, smul_smul]
  norm_num

theorem PolynomialDescriptor.operator_pencil_entry {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) (i j : A.index) :
    evalAlgebraMatrix A.D s i j =
      algebraMap ℂ R (A.constantPencil i j) + ∑ r, A.linearPencil r i j • s r := by
  change (FreeAlgebra.lift ℂ s) (A.D i j) = _
  rw [(A.affine i j).exists_coefficients.choose_spec.choose_spec]
  simp [PolynomialDescriptor.constantPencil, PolynomialDescriptor.linearPencil]

theorem PolynomialDescriptor.operator_row_constant {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) :
    evalAlgebraMatrix A.u s = A.constantRow.map (algebraMap ℂ R) := by
  ext i j
  change (FreeAlgebra.lift ℂ s) (A.u i j) = _
  rw [(A.constant_u i j).choose_spec]
  simp [PolynomialDescriptor.constantRow]

theorem PolynomialDescriptor.operator_column_constant {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) :
    evalAlgebraMatrix A.v s = A.constantColumn.map (algebraMap ℂ R) := by
  ext i j
  change (FreeAlgebra.lift ℂ s) (A.v i j) = _
  rw [(A.constant_v i j).choose_spec]
  simp [PolynomialDescriptor.constantColumn]

/-- The operator Schur matrix is the evaluation of the same fixed Hermitian
coefficient pencil used for finite matrices. -/
theorem PolynomialDescriptor.operator_pencil_eq_schur {k : ℕ} {p : NCPolynomial k}
    (A : PolynomialDescriptor p) (s : Fin k → R) (hs : ∀ r, star (s r) = s r) (z : ℂ) :
    let b := operatorDoubledColumn (evalAlgebraMatrix A.u s) (evalAlgebraMatrix A.v s)
    let D := operatorDoubledAuxiliary (evalAlgebraMatrix A.D s)
    Matrix.fromBlocks (fun (_ _ : Unit) => -(z • (1 : R))) b.conjTranspose b D =
      (fun i j => algebraMap ℂ R (A.indexedConstant i j) -
        (z * (if i = Sum.inl () ∧ j = Sum.inl () then 1 else 0)) • (1 : R) -
          ∑ r, A.indexedCoefficient r i j • s r) := by
  dsimp only
  rw [A.operator_row_constant, A.operator_column_constant]
  ext i j
  rcases i with (_ | (i | i)) <;> rcases j with (_ | (j | j))
  all_goals
    simp [PolynomialDescriptor.indexedConstant, PolynomialDescriptor.indexedCoefficient,
      operatorDoubledColumn, operatorDoubledAuxiliary, doubledColumn, doubledAuxiliary,
      Matrix.fromBlocks, Matrix.fromRows, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, A.operator_pencil_entry,
      Algebra.algebraMap_eq_smul_one, star_smul, smul_smul, hs, Finset.sum_neg_distrib,
      neg_smul, sub_neg_eq_add]
  all_goals abel

end PolynomialWigner
