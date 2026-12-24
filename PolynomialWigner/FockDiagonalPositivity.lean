import PolynomialWigner.FockPositivity

/-! Vacuum compression of the resolvent Ward identity with general nonnegative
scalar diagonal damping. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace PolynomialWigner.Fock
variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

theorem diagonal_operator_eq_sum_projections (w : n → ℝ) :
    Matrix.diagonal (fun i => (w i : ℂ) • (1 : Operator k)) =
      ∑ i, (w i : ℂ) • physicalProjection i := by
  apply Matrix.ext
  intro a b
  by_cases hab : a=b
  · subst b
    simp [Matrix.sum_apply,Matrix.smul_apply,physicalProjection,Matrix.diagonal_apply]
  · simp [Matrix.sum_apply,Matrix.smul_apply,physicalProjection,Matrix.diagonal_apply,hab]

theorem matrixExpectation_diagonal_posSemidef (R : Matrix n n (Operator k))
    (w : n → ℝ) (hw : ∀i,0 ≤ w i) :
    (matrixExpectation (R * Matrix.diagonal (fun i => (w i : ℂ) • (1 : Operator k)) *
      R.conjTranspose)).PosSemidef := by
  rw [diagonal_operator_eq_sum_projections]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,map_sum,map_smul]
  have hp (i) := posSemidef_real_smul (matrixExpectation_projection_posSemidef R i) (hw i)
  constructor
  · simp only [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => (hp i).1)
  · intro x
    have he : dotProduct (star x) ((∑ i, (w i : ℂ) • matrixExpectation
        (R * physicalProjection i * R.conjTranspose)) *ᵥ x) =
        ∑ i, dotProduct (star x) (((w i : ℂ) • matrixExpectation
        (R * physicalProjection i * R.conjTranspose)) *ᵥ x) := by
      simp only [dotProduct,Matrix.mulVec,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [he]
    exact Finset.sum_nonneg (fun i _ => (hp i).2 x)

theorem matrixExpectation_diagonal_ward (A R : Matrix n n (Operator k)) (w : n → ℝ)
    (hR : R*A=1)
    (hA : A.conjTranspose-A=(2*Complex.I) •
      Matrix.diagonal (fun i => (w i : ℂ) • (1 : Operator k))) :
    hermitianImag (matrixExpectation R) =
      matrixExpectation (R * Matrix.diagonal (fun i => (w i : ℂ) • (1 : Operator k)) *
        R.conjTranspose) := by
  have hstar : A.conjTranspose*R.conjTranspose=1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hR
  have h := inverse_difference A A.conjTranspose R R.conjTranspose hR hstar
  rw [hA,mul_smul_comm,smul_mul_assoc] at h
  have he := congrArg matrixExpectation h
  simp only [map_sub,map_smul,matrixExpectation_conjTranspose] at he
  rw [hermitianImag,he,smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),one_smul]

theorem matrixExpectation_diagonal_imaginary_posSemidef
    (A R : Matrix n n (Operator k)) (w : n → ℝ) (hw : ∀i,0 ≤ w i)
    (hR : R*A=1)
    (hA : A.conjTranspose-A=(2*Complex.I) •
      Matrix.diagonal (fun i => (w i : ℂ) • (1 : Operator k))) :
    (hermitianImag (matrixExpectation R)).PosSemidef := by
  rw [matrixExpectation_diagonal_ward A R w hR hA]
  exact matrixExpectation_diagonal_posSemidef R w hw

end PolynomialWigner.Fock
