import PolynomialWigner.BoundaryStability
import PolynomialWigner.Schur

/-! The exact imaginary-part identity for a finite-dimensional Dyson solution.
Strictly positive damping upgrades semidefinite imaginary part to definiteness. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
set_option maxHeartbeats 800000
namespace PolynomialWigner
namespace Pencil
variable {k d : ℕ} (L : Pencil k d)

theorem variance_posSemidef {P : InternalMatrix d} (hP : P.PosSemidef) :
    (L.variance P).PosSemidef := by
  have hp (r : Fin k) : (L.K r * P * L.K r).PosSemidef := by
    simpa only [L.hermitian r] using hP.mul_mul_conjTranspose_same (L.K r)
  constructor
  · change (∑ r, L.K r*P*L.K r).conjTranspose=∑ r, L.K r*P*L.K r
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun r _ => (hp r).1)
  · intro x
    change dotProduct (star x) ((∑ r, L.K r*P*L.K r)*ᵥ x) ≥ 0
    have he : dotProduct (star x) ((∑ r, L.K r*P*L.K r)*ᵥ x) =
        ∑ r, dotProduct (star x) ((L.K r*P*L.K r)*ᵥ x) := by
      simp only [dotProduct,Matrix.mulVec,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext a
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [he]
    exact Finset.sum_nonneg (fun r _ => (hp r).2 x)

theorem dyson_imaginary_identity (A M : InternalMatrix d)
    (hM : M*(A-L.variance M)=1) :
    hermitianImag M = M*(-hermitianImag A+L.variance (hermitianImag M))*M.conjTranspose := by
  have hstar : (A-L.variance M).conjTranspose*M.conjTranspose=1 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hM
  have h := inverse_difference (A-L.variance M) (A-L.variance M).conjTranspose
    M M.conjTranspose hM hstar
  have hv : L.variance (hermitianImag M) =
      (2*Complex.I)⁻¹ • (L.variance M-L.variance M.conjTranspose) := by
    change (varianceMap L.K) ((2*Complex.I)⁻¹ • (M-M.conjTranspose)) = _
    rw [map_smul,map_sub]
    rfl
  have hm : (2*Complex.I)⁻¹ •
      ((A-L.variance M).conjTranspose-(A-L.variance M)) =
      -hermitianImag A+L.variance (hermitianImag M) := by
    rw [Matrix.conjTranspose_sub,L.variance_conjTranspose,hv,hermitianImag]
    module
  calc
    hermitianImag M = (2*Complex.I)⁻¹ •
        (M*((A-L.variance M).conjTranspose-(A-L.variance M))*M.conjTranspose) :=
      congrArg (fun T => (2*Complex.I)⁻¹ • T) h
    _ = M*((2*Complex.I)⁻¹ •
        ((A-L.variance M).conjTranspose-(A-L.variance M)))*M.conjTranspose := by
      simp only [mul_smul_comm,smul_mul_assoc]
    _ = _ := by rw [hm]

theorem dyson_imaginary_posDef (A M : InternalMatrix d)
    (hM : M*(A-L.variance M)=1)
    (hA : (-hermitianImag A).PosDef) (hP : (hermitianImag M).PosSemidef) :
    (hermitianImag M).PosDef := by
  rw [L.dyson_imaginary_identity A M hM]
  apply (hA.add_posSemidef (L.variance_posSemidef hP)).mul_mul_conjTranspose_same
  apply Matrix.vecMul_injective_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det M).mpr
  have hh := congrArg Matrix.det hM
  rw [Matrix.det_mul,Matrix.det_one] at hh
  apply isUnit_iff_ne_zero.mpr
  intro he
  rw [he,zero_mul] at hh
  exact zero_ne_one hh

end Pencil
end PolynomialWigner
