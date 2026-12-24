import PolynomialWigner.FiniteWordEvaluation
import PolynomialWigner.PolynomialLinearization

/-! Assembly identities for the minimal Hermitian polynomial pencil. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] [Fintype κ] [DecidableEq κ]

theorem basisStateColumn_zero (B : Basis κ ℂ V) : basisStateColumn B (0 : V) = 0 := by
  ext i u
  simp [basisStateColumn]

theorem basisOutputRow_neg (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ) :
    basisOutputRow B (-c) = -basisOutputRow B c := rfl

theorem toMatrix_smulRight (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ) (x : V) :
    LinearMap.toMatrix B B (c.smulRight x) = basisStateColumn B x * basisOutputRow B c := by
  ext i j
  simp [LinearMap.toMatrix_apply, basisStateColumn, basisOutputRow, Matrix.mul_apply, mul_comm]

/-- The metric sends the descriptor input to the conjugate output column. -/
theorem descriptorHankelMatrix_mul_input
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ V) :
    descriptorHankelMatrix A b c hr B * basisStateColumn B b = (basisOutputRow B c).conjTranspose := by
  ext i u
  have he := descriptorHankelForm_basis_right A b c hr B (B i) b
  have ht : descriptorHankelForm A b c hr (B i) b = star (c (B i)) := by
    rw [descriptorHankelForm_hermitian A b c hr hs, descriptorHankelForm_input A b c hr hs]
  rw [ht] at he
  simpa [Matrix.mul_apply, descriptorHankelMatrix, basisStateColumn, basisOutputRow,
    Matrix.conjTranspose_apply, mul_comm] using he.symm

/-- Coordinate form of the rank-one feedback update. -/
theorem toMatrix_polynomialReciprocal {k : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (r : Fin k) :
    LinearMap.toMatrix B B (polynomialReciprocalTuple p r) =
      LinearMap.toMatrix B B (polynomialMinimalTuple p r) +
        basisStateColumn B (polynomialMinimalInput p r) *
          basisOutputRow B (polynomialReciprocalOutput p) := by
  rw [polynomialReciprocalTuple, feedbackTuple, map_sub, toMatrix_smulRight,
    polynomialReciprocalOutput, basisOutputRow_neg, Matrix.mul_neg]
  exact sub_eq_add_neg _ _

/-- The two coordinate columns defining the physical direction are normalized. -/
theorem basisOutputRow_mul_input (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ)
    (b : V) (hb : c b = 1) : basisOutputRow B c * basisStateColumn B b = 1 := by
  ext u v
  cases u
  cases v
  simpa using (basisOutputRow_mul_basisStateColumn B c b).trans hb

theorem polynomialMinimal_amplified_inverse {k N : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    let T := ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r)
    (1 - T) * finiteGeometricSum T (freeDegree p) = 1 ∧
      finiteGeometricSum T (freeDegree p) * (1 - T) = 1 := by
  intro T
  have hn := jointlyNilpotent_toMatrix (polynomialMinimalTuple p) B (freeDegree p)
    (polynomialMinimalTuple_jointlyNilpotent p)
  have hk := jointlyNilpotent_kronecker _ X (freeDegree p) hn
  have ht : T ^ freeDegree p = 0 := sum_pow_eq_zero_of_jointlyNilpotent _ _ hk
  exact ⟨finiteGeometricSum_left_inverse ht, finiteGeometricSum_right_inverse ht⟩

/-- Feedback commutes with simultaneous noncommuting matrix substitution. -/
theorem polynomialReciprocal_amplified_feedback {k N : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) (X r)) =
      (∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r)) +
        (∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r)) *
          Matrix.kronecker (basisOutputRow B (polynomialReciprocalOutput p))
            (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp_rw [toMatrix_polynomialReciprocal, Matrix.kronecker, Matrix.add_kronecker]
  rw [Finset.sum_add_distrib, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simpa using (kronecker_mul' (basisStateColumn B (polynomialMinimalInput p r))
    (basisOutputRow B (polynomialReciprocalOutput p)) (X r) (1 : Matrix (Fin N) (Fin N) ℂ)).symm

theorem polynomialMinimal_amplified_common_kernel {k N : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (b₀ : PolynomialMinimalState p)
    (hb : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r)) *
      Matrix.kronecker (basisStateColumn B b₀) (1 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro r _
  rw [kronecker_mul', toMatrix_mul_basisStateColumn, hb r, basisStateColumn_zero]
  exact Matrix.zero_kronecker _

theorem basisOutputRow_amplified_normalized {N : ℕ} (B : Basis κ ℂ V) (c : V →ₗ[ℂ] ℂ)
    (b : V) (hb : c b = 1) :
    Matrix.kronecker (basisOutputRow B c) (1 : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.kronecker (basisStateColumn B b) (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [kronecker_mul', basisOutputRow_mul_input B c b hb, Matrix.one_mul]
  exact Matrix.one_kronecker_one

/-- The normalized FM transfer polynomial is the original evaluation plus its
explicit scalar constant correction. -/
theorem polynomialMinimal_normalized_transfer {k N : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    1 - Matrix.kronecker (basisOutputRow B (polynomialReciprocalOutput p))
        (1 : Matrix (Fin N) (Fin N) ℂ) *
      finiteGeometricSum
        (∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r))
        (freeDegree p) *
      (∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r)) =
    unitMatrixAmplification (evalMatrix p X) + (1 - freeCoefficients p []) • 1 := by
  have hC : Matrix.kronecker (basisOutputRow B (polynomialReciprocalOutput p))
      (1 : Matrix (Fin N) (Fin N) ℂ) =
      -Matrix.kronecker (basisOutputRow B (polynomialMinimalOutput p))
        (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [polynomialReciprocalOutput, basisOutputRow, Matrix.kronecker, Matrix.kroneckerMap]
  rw [hC, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, polynomialMinimal_matrix_eval p B X]
  module

/-- The original polynomial is identified by a normalized polynomial column
of the constructed minimal reciprocal pencil. -/
theorem polynomialMinimal_normalized_column {k N : ℕ} (p : NCPolynomial k)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    let T := ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r)
    let A := ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) (X r)
    let C := Matrix.kronecker (basisOutputRow B (polynomialReciprocalOutput p))
      (1 : Matrix (Fin N) (Fin N) ℂ)
    let b := Matrix.kronecker (basisStateColumn B b₀) (1 : Matrix (Fin N) (Fin N) ℂ)
    let f := unitMatrixAmplification (evalMatrix p X) + (1 - freeCoefficients p []) • 1
    let U := b * f + finiteGeometricSum T (freeDegree p) *
      (∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r))
    C * U = 1 ∧ (1 - A) * U = b * f := by
  intro T A C b f U
  have h := feedback_polynomial_column T (finiteGeometricSum T (freeDegree p))
    (∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r)) b C
    (basisOutputRow_amplified_normalized B _ b₀ hb)
    (polynomialMinimal_amplified_common_kernel p B b₀ hN X)
    (polynomialMinimal_amplified_inverse p B X).1
  dsimp only at h
  rw [polynomialMinimal_normalized_transfer p B X] at h
  have hA := polynomialReciprocal_amplified_feedback p B X
  change A = T + _ * C at hA
  rw [← hA] at h
  exact h

end PolynomialWigner
