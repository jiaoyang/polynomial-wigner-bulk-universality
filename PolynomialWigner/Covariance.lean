import PolynomialWigner.Algebra
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr

/-!
# The two finite covariance channels

The identities below prove the coordinate contractions in (3.27) and (4.30).
Physical indices are the outer matrix indices; entries may themselves be
internal matrices. Thus transposing the outer matrix is precisely physical
partial transpose, without transposing any internal coefficient.

We first use ordered pairs of coordinates. Each off-diagonal direction then
appears twice, giving weights `1/2` in the real case and `1/4` in the complex
case. Diagonal corrections restore arbitrary diagonal variances.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators

section BlockChannels

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [Algebra ℂ R]

/-- The real symmetric physical coordinate, carrying an internal coefficient. -/
def realCoordinate (K : R) (i j : n) : Matrix n n R :=
  Matrix.stdBasisMatrix i j K + Matrix.stdBasisMatrix j i K

/-- The imaginary Hermitian physical coordinate. -/
def imaginaryCoordinate (K : R) (i j : n) : Matrix n n R :=
  Complex.I • (Matrix.stdBasisMatrix i j K - Matrix.stdBasisMatrix j i K)

omit [Algebra ℂ R] in
/-- Reversed physical indices give the internal partial-trace channel. -/
theorem reversed_coordinate_contraction (K : R) (A : Matrix n n R) :
    (∑ i, ∑ j, Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix j i K) =
      Matrix.diagonal (fun _ => K * (∑ j, A j j) * K) := by
  simp_rw [Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix]
  ext a b
  simp only [Matrix.sum_apply,
    Matrix.stdBasisMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp [Finset.mul_sum, Finset.sum_mul]
  · have hne : ∀ i : n, ¬ (i = a ∧ i = b) := by
      intro i h
      exact hab (h.1.symm.trans h.2)
    simp [hab, hne]

omit [Algebra ℂ R] in
/-- Parallel physical indices give the physical-transpose channel. -/
theorem parallel_coordinate_contraction (K : R) (A : Matrix n n R) :
    (∑ i, ∑ j, Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix i j K) =
      Matrix.of (fun i j => K * A j i * K) := by
  simp_rw [Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix]
  ext a b
  simp [Matrix.sum_apply,
    Matrix.stdBasisMatrix, Matrix.of_apply, ite_and]

/-- The imaginary direction cancels the parallel channel and doubles the
reversed channel when added to the real direction. -/
theorem real_imaginary_coordinate_contraction (K : R) (A : Matrix n n R) (i j : n) :
    realCoordinate K i j * A * realCoordinate K i j +
      imaginaryCoordinate K i j * A * imaginaryCoordinate K i j =
    (2 : ℂ) • (Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix j i K +
      Matrix.stdBasisMatrix j i K * A * Matrix.stdBasisMatrix i j K) := by
  unfold realCoordinate imaginaryCoordinate
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
    neg_one_smul, two_smul]
  noncomm_ring

/-- Exact real reference covariance, with reference diagonal variance `2`.
Multiplication by `N⁻¹` supplies Wigner normalization. -/
theorem real_reference_covariance (K : R) (A : Matrix n n R) :
    (1 / 2 : ℂ) • (∑ i, ∑ j, realCoordinate K i j * A * realCoordinate K i j) =
      Matrix.diagonal (fun _ => K * (∑ j, A j j) * K) +
      Matrix.of (fun i j => K * A j i * K) := by
  have hswap₁ :
      (∑ i, ∑ j, Matrix.stdBasisMatrix j i K * A * Matrix.stdBasisMatrix j i K) =
      ∑ i, ∑ j, Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix i j K :=
    Finset.sum_comm
  have hswap₂ :
      (∑ i, ∑ j, Matrix.stdBasisMatrix j i K * A * Matrix.stdBasisMatrix i j K) =
      ∑ i, ∑ j, Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix j i K :=
    Finset.sum_comm
  simp only [realCoordinate, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hswap₁, hswap₂, reversed_coordinate_contraction, parallel_coordinate_contraction]
  module

/-- Exact complex reference covariance, with reference diagonal variance `1`.
The transpose channel disappears by the cancellation of real and imaginary
coordinate contributions. -/
theorem complex_reference_covariance (K : R) (A : Matrix n n R) :
    (1 / 4 : ℂ) • (∑ i, ∑ j,
      (realCoordinate K i j * A * realCoordinate K i j +
        imaginaryCoordinate K i j * A * imaginaryCoordinate K i j)) =
      Matrix.diagonal (fun _ => K * (∑ j, A j j) * K) := by
  simp_rw [real_imaginary_coordinate_contraction]
  simp only [← Finset.smul_sum, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, Matrix.stdBasisMatrix j i K * A * Matrix.stdBasisMatrix i j K) =
      ∑ i, ∑ j, Matrix.stdBasisMatrix i j K * A * Matrix.stdBasisMatrix j i K
      from Finset.sum_comm]
  rw [reversed_coordinate_contraction]
  module

/-- The correction for a nonreference diagonal variance profile is supported
on diagonal physical blocks. -/
theorem diagonal_profile_contraction (K : R) (A : Matrix n n R) (v : n → ℂ) :
    (∑ i, v i • (Matrix.stdBasisMatrix i i K * A * Matrix.stdBasisMatrix i i K)) =
      Matrix.diagonal (fun i => v i • (K * A i i * K)) := by
  simp_rw [Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix]
  ext a b
  simp only [Matrix.sum_apply,
    Matrix.smul_apply, Matrix.stdBasisMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp
  · have hne : ∀ i : n, ¬ (i = a ∧ i = b) := by
      intro i h
      exact hab (h.1.symm.trans h.2)
    simp [hab, hne]

end BlockChannels

section UpperCoordinates

variable {n V : Type*} [Fintype n] [LinearOrder n]
variable [AddCommGroup V] [Module ℂ V]

/-- Counting the two ordered copies of each off-diagonal coordinate. -/
theorem sum_symmetric_ordered_pairs (f : n → n → V) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) =
      (2 : ℂ) • (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, f i i := by
  have hsplit : ∀ i j, f i j =
      (if i < j then f i j else 0) +
      (if j < i then f j i else 0) +
      (if i = j then f i i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_ge (le_of_lt h), ne_of_lt h]
    · subst j
      simp
    · simp [h, not_lt_of_ge (le_of_lt h), ne_of_gt h, hf i j]
  calc
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j,
        ((if i < j then f i j else 0) +
        (if j < i then f j i else 0) +
        (if i = j then f i i else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hsplit i j
    _ = (2 : ℂ) • (∑ i, ∑ j, if i < j then f i j else 0) + ∑ i, f i i := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, if j < i then f j i else 0) =
        ∑ i, ∑ j, if i < j then f i j else 0 from Finset.sum_comm]
      simp [two_smul]

end UpperCoordinates

section ActualCovariances

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R] [Algebra ℂ R]

/-- The actual real-coordinate covariance sum before the common factor `N⁻¹`.
The diagonal profile `v i` is `N E(Xᵢᵢ²)`. -/
def realCovarianceSum (K : R) (v : n → ℂ) (A : Matrix n n R) : Matrix n n R :=
  (∑ i, ∑ j, if i < j then realCoordinate K i j * A * realCoordinate K i j else 0) +
  ∑ i, v i • (Matrix.stdBasisMatrix i i K * A * Matrix.stdBasisMatrix i i K)

/-- The actual complex-coordinate covariance sum. The variance of each of
the real and imaginary off-diagonal coordinates is `1/(2N)`. -/
def complexCovarianceSum (K : R) (v : n → ℂ) (A : Matrix n n R) : Matrix n n R :=
  (1 / 2 : ℂ) • (∑ i, ∑ j, if i < j then
    (realCoordinate K i j * A * realCoordinate K i j +
      imaginaryCoordinate K i j * A * imaginaryCoordinate K i j) else 0) +
  ∑ i, v i • (Matrix.stdBasisMatrix i i K * A * Matrix.stdBasisMatrix i i K)

private theorem real_coordinate_diagonal (K : R) (A : Matrix n n R) (i : n) :
    realCoordinate K i i * A * realCoordinate K i i =
      (4 : ℂ) • (Matrix.stdBasisMatrix i i K * A * Matrix.stdBasisMatrix i i K) := by
  simp only [realCoordinate, add_mul, mul_add]
  module

omit [Fintype n] in
private theorem imaginary_coordinate_diagonal (K : R) (i : n) :
    imaginaryCoordinate K i i = 0 := by
  simp [imaginaryCoordinate]

omit [Fintype n] in
private theorem imaginary_coordinate_swap (K : R) (i j : n) :
    imaginaryCoordinate K j i = -imaginaryCoordinate K i j := by
  simp only [imaginaryCoordinate, ← smul_neg, neg_sub]

/-- Equation (3.27) for the real symmetry class, including arbitrary diagonal
variances, in physical block notation. -/
theorem real_covariance_channels (K : R) (v : n → ℂ) (A : Matrix n n R) :
    realCovarianceSum K v A =
      Matrix.diagonal (fun _ => K * (∑ j, A j j) * K) +
      Matrix.of (fun i j => K * A j i * K) +
      Matrix.diagonal (fun i => (v i - 2) • (K * A i i * K)) := by
  have hs := sum_symmetric_ordered_pairs
    (fun i j => realCoordinate K i j * A * realCoordinate K i j)
    (by intros; simp [realCoordinate, add_comm])
  simp_rw [real_coordinate_diagonal] at hs
  rw [← Finset.smul_sum] at hs
  rw [← real_reference_covariance, ← diagonal_profile_contraction]
  rw [hs]
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  unfold realCovarianceSum
  module

/-- Equation (3.27) for the complex symmetry class. The real and imaginary
coordinate contributions cancel the physical-transpose channel exactly. -/
theorem complex_covariance_channels (K : R) (v : n → ℂ) (A : Matrix n n R) :
    complexCovarianceSum K v A =
      Matrix.diagonal (fun _ => K * (∑ j, A j j) * K) +
      Matrix.diagonal (fun i => (v i - 1) • (K * A i i * K)) := by
  have hsym : ∀ i j,
      realCoordinate K i j * A * realCoordinate K i j +
        imaginaryCoordinate K i j * A * imaginaryCoordinate K i j =
      realCoordinate K j i * A * realCoordinate K j i +
        imaginaryCoordinate K j i * A * imaginaryCoordinate K j i := by
    intro i j
    rw [imaginary_coordinate_swap K j i]
    simp [realCoordinate, add_comm]
  have hs := sum_symmetric_ordered_pairs _ hsym
  simp only [imaginary_coordinate_diagonal, zero_mul, mul_zero, add_zero,
    real_coordinate_diagonal, ← Finset.smul_sum] at hs
  rw [← complex_reference_covariance, ← diagonal_profile_contraction]
  rw [hs]
  simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, one_smul]
  unfold complexCovarianceSum
  module

end ActualCovariances

section BilinearCovariances

variable {n : Type*} [Fintype n] [LinearOrder n]

omit [LinearOrder n] in
/-- The real coordinate trace pairing is the sum of the reversed-index and
parallel-index trace channels. -/
theorem real_bilinear_reference_covariance (A B : Matrix n n ℂ) :
    (1 / 2 : ℂ) * (∑ i, ∑ j, (A i j + A j i) * (B i j + B j i)) =
      Matrix.trace (A * B) + Matrix.trace (A * B.transpose) := by
  have h₁ : (∑ i, ∑ j, A j i * B j i) = ∑ i, ∑ j, A i j * B i j :=
    Finset.sum_comm
  have h₂ : (∑ i, ∑ j, A j i * B i j) = ∑ i, ∑ j, A i j * B j i :=
    Finset.sum_comm
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [h₁, h₂]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  ring

omit [LinearOrder n] in
/-- For complex coordinates the imaginary direction cancels the parallel
trace channel, exactly as in (4.30). -/
theorem complex_bilinear_reference_covariance (A B : Matrix n n ℂ) :
    (1 / 4 : ℂ) * (∑ i, ∑ j,
      ((A i j + A j i) * (B i j + B j i) +
        (Complex.I * (A i j - A j i)) * (Complex.I * (B i j - B j i)))) =
      Matrix.trace (A * B) := by
  have hpair : ∀ a b c d : ℂ,
      (a + b) * (c + d) + (Complex.I * (a - b)) * (Complex.I * (c - d)) =
        2 * (a * d + b * c) := by
    intro a b c d
    linear_combination (a - b) * (c - d) * Complex.I_mul_I
  simp_rw [hpair]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, 2 * (A j i * B i j)) =
    ∑ i, ∑ j, 2 * (A i j * B j i) from Finset.sum_comm]
  simp only [← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  ring

/-- Equation (4.30) in the real case with the omitted diagonal correction
included. To obtain normalized traces and Wigner variances, multiply both
sides by `N⁻³` and sum over the input label. -/
theorem real_bilinear_covariance_channels (A B : Matrix n n ℂ) (v : n → ℂ) :
    (∑ i, ∑ j, if i < j then (A i j + A j i) * (B i j + B j i) else 0) +
        (∑ i, v i * (A i i * B i i)) =
      Matrix.trace (A * B) + Matrix.trace (A * B.transpose) +
        ∑ i, (v i - 2) * (A i i * B i i) := by
  have hs := sum_symmetric_ordered_pairs
    (fun i j => (A i j + A j i) * (B i j + B j i))
    (by intros; simp [add_comm])
  have hdiag : ∀ i, (A i i + A i i) * (B i i + B i i) = 4 * (A i i * B i i) := by
    intro i
    ring
  simp_rw [hdiag] at hs
  simp only [smul_eq_mul, ← Finset.mul_sum] at hs
  rw [← real_bilinear_reference_covariance, hs]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Equation (4.30) in the complex case with arbitrary diagonal profile. -/
theorem complex_bilinear_covariance_channels (A B : Matrix n n ℂ) (v : n → ℂ) :
    (1 / 2 : ℂ) * (∑ i, ∑ j, if i < j then
      ((A i j + A j i) * (B i j + B j i) +
        (Complex.I * (A i j - A j i)) * (Complex.I * (B i j - B j i))) else 0) +
        (∑ i, v i * (A i i * B i i)) =
      Matrix.trace (A * B) + ∑ i, (v i - 1) * (A i i * B i i) := by
  have hsym : ∀ i j,
      (A i j + A j i) * (B i j + B j i) +
        (Complex.I * (A i j - A j i)) * (Complex.I * (B i j - B j i)) =
      (A j i + A i j) * (B j i + B i j) +
        (Complex.I * (A j i - A i j)) * (Complex.I * (B j i - B i j)) := by
    intros
    ring
  have hs := sum_symmetric_ordered_pairs _ hsym
  have hdiag : ∀ i,
      (A i i + A i i) * (B i i + B i i) +
        (Complex.I * (A i i - A i i)) * (Complex.I * (B i i - B i i)) =
          4 * (A i i * B i i) := by
    intro i
    ring
  simp_rw [hdiag] at hs
  simp only [smul_eq_mul, ← Finset.mul_sum] at hs
  rw [← complex_bilinear_reference_covariance, hs]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

omit [LinearOrder n] in
/-- Real symmetric physical trace matrices make the two real channels
equal. This is the exact source of the factor `2/β` in (4.24). -/
theorem real_bilinear_symmetric_channels (A B : Matrix n n ℂ)
    (hB : B.transpose = B) :
    (1 / 2 : ℂ) * (∑ i, ∑ j, (A i j + A j i) * (B i j + B j i)) =
      2 * Matrix.trace (A * B) := by
  rw [real_bilinear_reference_covariance, hB]
  ring

end BilinearCovariances

section BlockTracePairings

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [Algebra ℂ R]

/-- Contract the internal coefficient and internal trace while retaining the
physical matrix indices. For internal matrices, `φ` is their matrix trace. -/
def physicalTraceMatrix (φ : R →ₗ[ℂ] ℂ) (K : R) (A : Matrix n n R) : Matrix n n ℂ :=
  Matrix.of (fun i j => φ (K * A i j))

omit [Algebra ℂ R] in
/-- Multiplication by one physical coordinate extracts the opposite block. -/
theorem trace_coordinate_mul (K : R) (A : Matrix n n R) (i j : n) :
    Matrix.trace (Matrix.stdBasisMatrix i j K * A) = K * A j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.stdBasisMatrix, ite_and]

/-- Trace pairing of an actual real coordinate. -/
theorem trace_real_coordinate_mul (φ : R →ₗ[ℂ] ℂ) (K : R) (A : Matrix n n R) (i j : n) :
    φ (Matrix.trace (realCoordinate K i j * A)) =
      physicalTraceMatrix φ K A j i + physicalTraceMatrix φ K A i j := by
  simp [realCoordinate, add_mul, trace_coordinate_mul, physicalTraceMatrix]

/-- Trace pairing of an actual imaginary coordinate. -/
theorem trace_imaginary_coordinate_mul (φ : R →ₗ[ℂ] ℂ) (K : R) (A : Matrix n n R) (i j : n) :
    φ (Matrix.trace (imaginaryCoordinate K i j * A)) =
      Complex.I * (physicalTraceMatrix φ K A j i - physicalTraceMatrix φ K A i j) := by
  simp [imaginaryCoordinate, smul_mul_assoc, sub_mul, trace_coordinate_mul,
    physicalTraceMatrix]

end BlockTracePairings

section FullTraceCovariance

variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R] [Algebra ℂ R]

/-- The full real trace covariance, before multiplying by `N⁻³`, with the
actual physical coordinate matrices and arbitrary diagonal profile. -/
theorem real_trace_covariance (φ : R →ₗ[ℂ] ℂ) (K : R) (A B : Matrix n n R) (v : n → ℂ) :
    (∑ i, ∑ j, if i < j then
      φ (Matrix.trace (realCoordinate K i j * A)) *
        φ (Matrix.trace (realCoordinate K i j * B)) else 0) +
      (∑ i, v i * (φ (Matrix.trace (Matrix.stdBasisMatrix i i K * A)) *
        φ (Matrix.trace (Matrix.stdBasisMatrix i i K * B)))) =
    Matrix.trace (physicalTraceMatrix φ K A * physicalTraceMatrix φ K B) +
    Matrix.trace (physicalTraceMatrix φ K A * (physicalTraceMatrix φ K B).transpose) +
      ∑ i, (v i - 2) * (physicalTraceMatrix φ K A i i * physicalTraceMatrix φ K B i i) := by
  simp_rw [trace_real_coordinate_mul, trace_coordinate_mul]
  simpa only [physicalTraceMatrix, Matrix.of_apply, add_comm] using
    real_bilinear_covariance_channels (physicalTraceMatrix φ K A) (physicalTraceMatrix φ K B) v

/-- The full complex trace covariance, before multiplying by `N⁻³`. -/
theorem complex_trace_covariance (φ : R →ₗ[ℂ] ℂ) (K : R) (A B : Matrix n n R) (v : n → ℂ) :
    (1 / 2 : ℂ) * (∑ i, ∑ j, if i < j then
      (φ (Matrix.trace (realCoordinate K i j * A)) *
        φ (Matrix.trace (realCoordinate K i j * B)) +
      φ (Matrix.trace (imaginaryCoordinate K i j * A)) *
        φ (Matrix.trace (imaginaryCoordinate K i j * B))) else 0) +
      (∑ i, v i * (φ (Matrix.trace (Matrix.stdBasisMatrix i i K * A)) *
        φ (Matrix.trace (Matrix.stdBasisMatrix i i K * B)))) =
    Matrix.trace (physicalTraceMatrix φ K A * physicalTraceMatrix φ K B) +
      ∑ i, (v i - 1) * (physicalTraceMatrix φ K A i i * physicalTraceMatrix φ K B i i) := by
  simp_rw [trace_real_coordinate_mul, trace_imaginary_coordinate_mul, trace_coordinate_mul]
  have hpair : ∀ a b c d : ℂ,
      (b + a) * (d + c) + (Complex.I * (b - a)) * (Complex.I * (d - c)) =
        (a + b) * (c + d) + (Complex.I * (a - b)) * (Complex.I * (c - d)) := by
    intros
    ring
  simp_rw [hpair]
  simpa only [physicalTraceMatrix, Matrix.of_apply] using
    complex_bilinear_covariance_channels (physicalTraceMatrix φ K A) (physicalTraceMatrix φ K B) v

end FullTraceCovariance

section CovarianceBounds

variable {n : Type*} [Fintype n]

/-- The Hilbert--Schmidt norm, written explicitly to avoid any ambiguity with
the entrywise or operator norm instances for matrices. -/
def matrixHilbertSchmidt (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

theorem matrixHilbertSchmidt_transpose (A : Matrix n n ℂ) :
    matrixHilbertSchmidt A.transpose = matrixHilbertSchmidt A := by
  simp only [matrixHilbertSchmidt, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Cauchy--Schwarz for a weighted bilinear sum of matrix entries. -/
theorem norm_weighted_entry_sum_le (A B W : Matrix n n ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hW : ∀ i j, ‖W i j‖ ≤ C) :
    ‖∑ i, ∑ j, W i j * (A i j * B i j)‖ ≤
      C * (matrixHilbertSchmidt A * matrixHilbertSchmidt B) := by
  have hsum : ‖∑ i, ∑ j, W i j * (A i j * B i j)‖ ≤
      ∑ i, ∑ j, C * (‖A i j‖ * ‖B i j‖) := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hW i j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simp only [Fintype.sum_prod_type, matrixHilbertSchmidt] at hcs ⊢
  calc
    _ ≤ ∑ i, ∑ j, C * (‖A i j‖ * ‖B i j‖) := hsum
    _ = C * (∑ i, ∑ j, ‖A i j‖ * ‖B i j‖) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hC

/-- Trace Cauchy--Schwarz, without any self-adjointness hypothesis. -/
theorem norm_trace_mul_le_hilbertSchmidt (A B : Matrix n n ℂ) :
    ‖Matrix.trace (A * B)‖ ≤ matrixHilbertSchmidt A * matrixHilbertSchmidt B := by
  have h := norm_weighted_entry_sum_le A B.transpose (Matrix.of fun _ _ => 1) 1
    (by norm_num) (by intros; simp)
  simpa only [Matrix.of_apply, one_mul, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, matrixHilbertSchmidt_transpose] using h

variable [DecidableEq n]

/-- The diagonal variance correction satisfies the same Hilbert--Schmidt
bound as the two reference channels. -/
theorem norm_diagonal_pairing_le (A B : Matrix n n ℂ) (v : n → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖∑ i, v i * (A i i * B i i)‖ ≤
      C * (matrixHilbertSchmidt A * matrixHilbertSchmidt B) := by
  have h := norm_weighted_entry_sum_le A B (Matrix.diagonal v) C hC
    (by
      intro i j
      by_cases hij : i = j
      · subst j
        simpa using hv i
      · simpa [Matrix.diagonal_apply, hij] using hC)
  simpa [Matrix.diagonal_apply, ite_mul] using h

/-- Deterministic bound for the real bilinear covariance. After the common
factor `N⁻³`, this is the physical trace version of (3.29). -/
theorem norm_real_covariance_channels_le (A B : Matrix n n ℂ) (v : n → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ i, ‖v i - 2‖ ≤ C) :
    ‖Matrix.trace (A * B) + Matrix.trace (A * B.transpose) +
      ∑ i, (v i - 2) * (A i i * B i i)‖ ≤
    (2 + C) * (matrixHilbertSchmidt A * matrixHilbertSchmidt B) := by
  have h₁ := norm_trace_mul_le_hilbertSchmidt A B
  have h₂ := norm_trace_mul_le_hilbertSchmidt A B.transpose
  rw [matrixHilbertSchmidt_transpose] at h₂
  have hd := norm_diagonal_pairing_le A B (fun i => v i - 2) C hC hv
  calc
    _ ≤ (‖Matrix.trace (A * B)‖ + ‖Matrix.trace (A * B.transpose)‖) +
      ‖∑ i, (v i - 2) * (A i i * B i i)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by linarith

/-- Deterministic bound for the complex bilinear covariance. -/
theorem norm_complex_covariance_channels_le (A B : Matrix n n ℂ) (v : n → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ i, ‖v i - 1‖ ≤ C) :
    ‖Matrix.trace (A * B) + ∑ i, (v i - 1) * (A i i * B i i)‖ ≤
    (1 + C) * (matrixHilbertSchmidt A * matrixHilbertSchmidt B) := by
  have h₁ := norm_trace_mul_le_hilbertSchmidt A B
  have hd := norm_diagonal_pairing_le A B (fun i => v i - 1) C hC hv
  calc
    _ ≤ ‖Matrix.trace (A * B)‖ + ‖∑ i, (v i - 1) * (A i i * B i i)‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end CovarianceBounds

section InternalTraceBounds

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]

/-- Hilbert--Schmidt norm of a matrix written in physical blocks. -/
def blockHilbertSchmidt (A : Matrix n n (Matrix d d ℂ)) : ℝ :=
  Real.sqrt (∑ i, ∑ j, matrixHilbertSchmidt (A i j) ^ 2)

/-- Taking the internal trace against a fixed coefficient costs only its
Hilbert--Schmidt norm, independently of the number of physical indices. -/
theorem physicalTraceMatrix_hilbertSchmidt_le (K : Matrix d d ℂ)
    (A : Matrix n n (Matrix d d ℂ)) :
    matrixHilbertSchmidt (physicalTraceMatrix (Matrix.traceLinearMap d ℂ ℂ) K A) ≤
      matrixHilbertSchmidt K * blockHilbertSchmidt A := by
  have hK : 0 ≤ matrixHilbertSchmidt K := Real.sqrt_nonneg _
  calc
    _ ≤ Real.sqrt (∑ i, ∑ j, (matrixHilbertSchmidt K * matrixHilbertSchmidt (A i j)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      change ‖Matrix.trace (K * A i j)‖ ^ 2 ≤ _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_trace_mul_le_hilbertSchmidt K (A i j)) 2
    _ = Real.sqrt (matrixHilbertSchmidt K ^ 2 * (∑ i, ∑ j, matrixHilbertSchmidt (A i j) ^ 2)) := by
      simp only [mul_pow, Finset.mul_sum]
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
      rfl

variable [DecidableEq n]

/-- A uniform finite-dimensional constant times the two full
Hilbert--Schmidt norms controls the real trace covariance. The common
normalization `N⁻³` is proved separately below. -/
theorem norm_real_internal_covariance_le (K : Matrix d d ℂ)
    (A B : Matrix n n (Matrix d d ℂ)) (v : n → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ i, ‖v i - 2‖ ≤ C) :
    let H := physicalTraceMatrix (Matrix.traceLinearMap d ℂ ℂ) K
    ‖Matrix.trace (H A * H B) + Matrix.trace (H A * (H B).transpose) +
      ∑ i, (v i - 2) * (H A i i * H B i i)‖ ≤
    ((2 + C) * matrixHilbertSchmidt K ^ 2) * (blockHilbertSchmidt A * blockHilbertSchmidt B) := by
  dsimp only
  apply (norm_real_covariance_channels_le _ _ v C hC hv).trans
  have hA := physicalTraceMatrix_hilbertSchmidt_le K A
  have hB := physicalTraceMatrix_hilbertSchmidt_le K B
  have hprod := mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ (2 + C) * ((matrixHilbertSchmidt K * blockHilbertSchmidt A) *
      (matrixHilbertSchmidt K * blockHilbertSchmidt B)) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = _ := by ring

/-- The corresponding complex covariance bound. -/
theorem norm_complex_internal_covariance_le (K : Matrix d d ℂ)
    (A B : Matrix n n (Matrix d d ℂ)) (v : n → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hv : ∀ i, ‖v i - 1‖ ≤ C) :
    let H := physicalTraceMatrix (Matrix.traceLinearMap d ℂ ℂ) K
    ‖Matrix.trace (H A * H B) + ∑ i, (v i - 1) * (H A i i * H B i i)‖ ≤
    ((1 + C) * matrixHilbertSchmidt K ^ 2) * (blockHilbertSchmidt A * blockHilbertSchmidt B) := by
  dsimp only
  apply (norm_complex_covariance_channels_le _ _ v C hC hv).trans
  have hA := physicalTraceMatrix_hilbertSchmidt_le K A
  have hB := physicalTraceMatrix_hilbertSchmidt_le K B
  have hprod := mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    _ ≤ (1 + C) * ((matrixHilbertSchmidt K * blockHilbertSchmidt A) *
      (matrixHilbertSchmidt K * blockHilbertSchmidt B)) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = _ := by ring

end InternalTraceBounds

section Normalization

variable {r : Type*} [Fintype r]

/-- Combining finitely many input channels and the two normalized traces
gives the exact `N⁻³` scale in (3.29). The per-channel bounds above provide
`hchannel` with constants depending only on the fixed internal coefficients
and the uniformly bounded diagonal profiles. -/
theorem normalized_covariance_sum_bound (N : ℕ) (t : r → ℂ) (C : r → ℝ) (a b : ℝ)
    (hchannel : ∀ k, ‖t k‖ ≤ C k * (a * b)) :
    ‖(1 / (N : ℂ) ^ 3) * (∑ k, t k)‖ ≤
      ((∑ k, C k) / (N : ℝ) ^ 3) * (a * b) := by
  have ht : ‖∑ k, t k‖ ≤ (∑ k, C k) * (a * b) := by
    calc
      _ ≤ ∑ k, ‖t k‖ := norm_sum_le _ _
      _ ≤ ∑ k, C k * (a * b) := Finset.sum_le_sum (fun k _ => hchannel k)
      _ = _ := by rw [Finset.sum_mul]
  simp only [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (1 / (N : ℝ) ^ 3) * ((∑ k, C k) * (a * b)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

end Normalization

end PolynomialWigner
