import PolynomialWigner.FockCommutator
import PolynomialWigner.Algebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The Dyson identity for the concrete full-Fock resolvent.  The only input is
an actual two-sided inverse of the operator-valued linear pencil.  The quadratic
Dyson equation is derived from the rank-one right-annihilation commutator. -/
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
namespace PolynomialWigner.Fock
variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise vacuum compression of an operator-valued matrix. -/
def matrixExpectation : Matrix n n (Operator k) →ₗ[ℂ] Matrix n n ℂ :=
  expectation.toLinearMap.mapMatrix

@[simp] theorem matrixExpectation_apply (R : Matrix n n (Operator k)) (i j : n) :
    matrixExpectation R i j = expectation (R i j) := rfl

@[simp] theorem matrixExpectation_one :
    matrixExpectation (1 : Matrix n n (Operator k)) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, vacuum]

/-- A scalar matrix tensored with a bounded Fock operator. -/
def operatorTensor (K : Matrix n n ℂ) (T : Operator k) : Matrix n n (Operator k) :=
  fun i j => K i j • T

@[simp] theorem operatorTensor_apply (K : Matrix n n ℂ) (T : Operator k) (i j : n) :
    operatorTensor K T i j = K i j • T := rfl

/-- The concrete operator-valued linear pencil at a fixed spectral parameter. -/
def operatorPencil (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ) :
    Matrix n n (Operator k) :=
  operatorTensor K 1 - ∑ r, operatorTensor (Kr r) (semicircular r)

/-- Vacuum compression factors through a rank-one operator in the middle. -/
theorem matrixExpectation_vacuum_sandwich
    (R T : Matrix n n (Operator k)) (K : Matrix n n ℂ) :
    matrixExpectation (R * operatorTensor K vacuumProjection * T) =
      matrixExpectation R * K * matrixExpectation T := by
  apply Matrix.ext
  intro i j
  simp only [matrixExpectation_apply, Matrix.mul_apply, operatorTensor_apply,
    Finset.sum_mul, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
    expectation_vacuum_sandwich, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Extract a scalar coefficient matrix from the left of vacuum compression. -/
theorem matrixExpectation_tensor_mul
    (K : Matrix n n ℂ) (T : Operator k) (R : Matrix n n (Operator k)) :
    matrixExpectation (operatorTensor K T * R) =
      K * matrixExpectation (Matrix.diagonal (fun _ : n => T) * R) := by
  apply Matrix.ext
  intro i j
  change expectation (∑ a, (K i a • T) * R a j) =
    ∑ a, K i a * expectation ((Matrix.diagonal (fun _ : n => T) * R) a j)
  simp only [Matrix.diagonal_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The free derivative of the pencil is the actual vacuum projection. -/
theorem pencil_rightAnnihilation_commutator
    (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ) (r : Fin k) :
    operatorPencil K Kr * Matrix.diagonal (fun _ : n => rightAnnihilation r) -
      Matrix.diagonal (fun _ : n => rightAnnihilation r) * operatorPencil K Kr =
      operatorTensor (Kr r) vacuumProjection := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    operatorPencil, Matrix.sub_apply, Matrix.sum_apply, operatorTensor_apply,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Finset.sum_mul, Finset.mul_sum, rightAnnihilation_mul_semicircular,
    smul_add, Finset.sum_add_distrib]
  have hsum : (∑ s : Fin k, Kr s i j •
      (if r = s then (vacuumProjection : Operator k) else 0)) =
      Kr r i j • vacuumProjection := by
    simp [smul_ite]
  rw [hsum]
  abel

/-- An exact inverse commutator, valid in any noncommutative ring. -/
theorem inverse_commutator {R : Type*} [Ring R] (A L G : R)
    (hleft : G * L = 1) (hright : L * G = 1) :
    A * G - G * A = G * (L * A - A * L) * G := by
  calc
    A * G - G * A = (G * L) * A * G - G * A * (L * G) := by
      rw [hleft, hright]; simp
    _ = G * (L * A - A * L) * G := by noncomm_ring

/-- Semicircular integration by parts for the actual operator-valued inverse. -/
theorem matrixExpectation_semicircular_resolvent
    (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ)
    (R : Matrix n n (Operator k))
    (hleft : R * operatorPencil K Kr = 1) (hright : operatorPencil K Kr * R = 1)
    (r : Fin k) :
    matrixExpectation (Matrix.diagonal (fun _ : n => semicircular r) * R) =
      matrixExpectation R * Kr r * matrixExpectation R := by
  have hc := inverse_commutator (Matrix.diagonal (fun _ : n => rightAnnihilation r))
    (operatorPencil K Kr) R hleft hright
  rw [pencil_rightAnnihilation_commutator] at hc
  have he := congrArg matrixExpectation hc
  rw [matrixExpectation_vacuum_sandwich] at he
  rw [← he]
  apply Matrix.ext
  intro i j
  simp only [matrixExpectation_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, map_sub, expectation_mul_rightAnnihilation,
    expectation_rightAnnihilation_mul, sub_zero]

/-- Vacuum compression of a concrete Fock inverse satisfies the matrix Dyson
right-inverse identity.  No equation for the compressed matrix is a hypothesis. -/
theorem matrix_dyson_of_operator_inverse
    (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ)
    (R : Matrix n n (Operator k))
    (hleft : R * operatorPencil K Kr = 1) (hright : operatorPencil K Kr * R = 1) :
    (K - ∑ r, Kr r * matrixExpectation R * Kr r) * matrixExpectation R = 1 := by
  have h := congrArg matrixExpectation hright
  rw [matrixExpectation_one] at h
  simp only [operatorPencil, sub_mul, Finset.sum_mul, map_sub, map_sum,
    matrixExpectation_tensor_mul] at h
  have hid : Matrix.diagonal (fun _ : n => (1 : Operator k)) = 1 := by
    apply Matrix.ext
    intro i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hid, one_mul] at h
  simp_rw [matrixExpectation_semicircular_resolvent K Kr R hleft hright] at h
  simpa only [sub_mul, Finset.sum_mul, Matrix.mul_assoc] using h

/-- The vacuum-compressed matrix is invertible, even though a compression of
an arbitrary invertible operator need not be invertible.  Here the derived
Dyson identity supplies the missing finite-dimensional inverse. -/
theorem matrixExpectation_det_ne_zero
    (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ)
    (R : Matrix n n (Operator k))
    (hleft : R * operatorPencil K Kr = 1) (hright : operatorPencil K Kr * R = 1) :
    (matrixExpectation R).det ≠ 0 := by
  have hd := congrArg Matrix.det (matrix_dyson_of_operator_inverse K Kr R hleft hright)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  rw [hz, mul_zero] at hd
  exact zero_ne_one hd

/-- The inverse form of the physical Dyson equation. -/
theorem matrixExpectation_dyson
    (K : Matrix n n ℂ) (Kr : Fin k → Matrix n n ℂ)
    (R : Matrix n n (Operator k))
    (hleft : R * operatorPencil K Kr = 1) (hright : operatorPencil K Kr * R = 1) :
    (matrixExpectation R)⁻¹ = K - ∑ r, Kr r * matrixExpectation R * Kr r :=
  Matrix.inv_eq_left_inv (matrix_dyson_of_operator_inverse K Kr R hleft hright)

end PolynomialWigner.Fock
