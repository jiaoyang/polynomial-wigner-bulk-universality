import PolynomialWigner.FockDyson
import PolynomialWigner.Schur

/-! Vacuum compression preserves adjoints and the positive rank-one form in
the generalized Ward identity.  This proves matrix-valued Herglotz positivity
for the concrete Fock resolvent once the operator inverse is constructed. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder Matrix
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace PolynomialWigner
namespace Fock
variable {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]

/-- Vacuum compression commutes with the actual matrix adjoint. -/
theorem matrixExpectation_conjTranspose (R : Matrix n n (Operator k)) :
    matrixExpectation R.conjTranspose = (matrixExpectation R).conjTranspose := by
  apply Matrix.ext
  intro i j
  simp only [matrixExpectation_apply, Matrix.conjTranspose_apply, expectation_star]

/-- Gram matrices of finitely many Hilbert-space vectors are positive. -/
theorem hilbert_gram_posSemidef {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : n → H) :
    Matrix.PosSemidef (fun i j => ⟪v i, v j⟫_ℂ) := by
  constructor
  · apply Matrix.ext
    intro i j
    exact inner_conj_symm _ _
  · intro x
    have he : dotProduct (star x) ((fun i j => ⟪v i, v j⟫_ℂ) *ᵥ x) =
        ⟪∑ i, x i • v i, ∑ i, x i • v i⟫_ℂ := by
      rw [sum_inner]
      simp only [dotProduct, Matrix.mulVec, inner_sum,
        inner_smul_left, inner_smul_right, Pi.star_apply, Finset.mul_sum, starRingEnd_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    apply Complex.nonneg_iff.mpr
    exact ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩

/-- A column of operators gives a positive matrix after vacuum compression. -/
theorem expectation_operator_gram_posSemidef (A : n → Operator k) :
    Matrix.PosSemidef (fun i j => expectation (star (A i) * A j)) := by
  have he (i j : n) : expectation (star (A i) * A j) =
      ⟪A i (vacuum k), A j (vacuum k)⟫_ℂ := by
    rw [expectation_eq_inner, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp_rw [he]
  exact hilbert_gram_posSemidef _

/-- The distinguished physical projection in an operator matrix. -/
def physicalProjection (i₀ : n) : Matrix n n (Operator k) :=
  Matrix.diagonal (fun i => if i = i₀ then 1 else 0)

/-- The Ward quadratic form compresses to a genuine Hilbert-space Gram matrix. -/
theorem matrixExpectation_projection_posSemidef
    (R : Matrix n n (Operator k)) (i₀ : n) :
    (matrixExpectation (R * physicalProjection i₀ * R.conjTranspose)).PosSemidef := by
  have he : matrixExpectation (R * physicalProjection i₀ * R.conjTranspose) =
      fun i j => expectation (R i i₀ * star (R j i₀)) := by
    apply Matrix.ext
    intro i j
    simp only [matrixExpectation_apply, Matrix.mul_apply, physicalProjection,
      Matrix.conjTranspose_apply]
    simp [Matrix.diagonal_apply]
  rw [he]
  simpa only [star_star] using
    expectation_operator_gram_posSemidef (fun i => star (R i i₀))

/-- Nonnegative real multiples preserve positive semidefiniteness. -/
theorem posSemidef_real_smul {M : Matrix n n ℂ} (hM : M.PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) : ((η : ℂ) • M).PosSemidef := by
  constructor
  · change (((η : ℂ) • M).conjTranspose) = (η : ℂ) • M
    rw [Matrix.conjTranspose_smul, hM.1]
    simp
  · intro x
    simpa only [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul] using
      mul_nonneg (Complex.zero_le_real.mpr hη) (hM.2 x)

/-- The generalized Ward identity survives vacuum compression. -/
theorem matrixExpectation_ward (L R : Matrix n n (Operator k)) (i₀ : n) (η : ℝ)
    (hR : R * L = 1)
    (hL : L.conjTranspose - L = (2 * Complex.I * (η : ℂ)) • physicalProjection i₀) :
    hermitianImag (matrixExpectation R) =
      (η : ℂ) • matrixExpectation (R * physicalProjection i₀ * R.conjTranspose) := by
  have hstar : L.conjTranspose * R.conjTranspose = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hR
  have h := inverse_difference L L.conjTranspose R R.conjTranspose hR hstar
  rw [hL, mul_smul_comm, smul_mul_assoc] at h
  have he := congrArg matrixExpectation h
  simp only [map_sub, map_smul, matrixExpectation_conjTranspose] at he
  rw [hermitianImag, he, smul_smul]
  have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I * (η : ℂ)) = (η : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), one_mul]
  rw [hc]

/-- The imaginary part of the actual compressed resolvent is positive in the
upper half-plane. This follows from the inverse identity and Hilbert-space
positivity, rather than being imposed on a chosen Dyson solution. -/
theorem matrixExpectation_imaginary_posSemidef
    (L R : Matrix n n (Operator k)) (i₀ : n) (η : ℝ) (hη : 0 ≤ η)
    (hR : R * L = 1)
    (hL : L.conjTranspose - L = (2 * Complex.I * (η : ℂ)) • physicalProjection i₀) :
    (hermitianImag (matrixExpectation R)).PosSemidef := by
  rw [matrixExpectation_ward L R i₀ η hR hL]
  exact posSemidef_real_smul (matrixExpectation_projection_posSemidef R i₀) hη

end Fock
end PolynomialWigner
