import PolynomialWigner.ScalarContractions
import PolynomialWigner.ActualTraceCovariance

/-! The transpose and diagonal-variance channels in the scalar loop identity,
with their exact finite-size normalizations. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

section Trace
variable {n m : Type*} [Fintype n] [LinearOrder n] [Fintype m] [DecidableEq m]

theorem physicalLift_transpose_sandwich (K : Matrix m m ℂ)
    (G : Matrix n n (Matrix m m ℂ)) :
    Matrix.of (fun i j => K*G j i*K)=physicalLift K*G.transpose*physicalLift K := by
  ext i j a b
  simp [physicalLift,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]

theorem physicalScalarTrace_diagonal_mul (a : ℂ) (c : n → ℂ)
    (F : n → Matrix m m ℂ) (G : Matrix n n (Matrix m m ℂ)) :
    physicalScalarTrace a (Matrix.diagonal (fun i => c i • F i)*G)=
      a * ∑ i, c i * Matrix.trace (F i*G i i) := by
  have hp : Matrix.trace (Matrix.diagonal (fun i => c i • F i)*G)=
      ∑ i, c i • (F i*G i i) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,smul_mul_assoc]
  rw [physicalScalarTrace_apply,physicalBlockMean,hp,Matrix.trace_smul]
  simp only [smul_eq_mul,Matrix.trace_sum,Matrix.trace_smul]

theorem scalar_real_covariance_error (a : ℂ) (K : Matrix m m ℂ)
    (v : n → ℂ) (G : Matrix n n (Matrix m m ℂ)) :
    physicalScalarTrace a (realCovarianceError a K v G * G)=
      a*physicalScalarTrace a (physicalLift K*G.transpose*physicalLift K*G) +
        a^2 * ∑ i, (v i-2)*Matrix.trace (K*G i i*K*G i i) := by
  rw [realCovarianceError,smul_mul_assoc,map_smul,smul_eq_mul,add_mul,map_add,
    physicalLift_transpose_sandwich,physicalScalarTrace_diagonal_mul]
  ring

theorem scalar_complex_covariance_error (a : ℂ) (K : Matrix m m ℂ)
    (v : n → ℂ) (G : Matrix n n (Matrix m m ℂ)) :
    physicalScalarTrace a (complexCovarianceError a K v G * G)=
      a^2 * ∑ i, (v i-1)*Matrix.trace (K*G i i*K*G i i) := by
  rw [complexCovarianceError,smul_mul_assoc,map_smul,smul_eq_mul,
    physicalScalarTrace_diagonal_mul]
  ring

end Trace

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The exact diagonal correction (4.28). -/
def scalarDiagonalCorrection {d N : ℕ} (P : Pencil k d)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) : ℂ :=
  (N:ℂ)⁻¹ ^ 2 * ∑ r,∑ i, ((W.diagonalVarianceProfile N r i:ℂ)-2/β.value)*
    Matrix.trace (P.K r*G i i*P.K r*G i i)

/-- Equation (4.27) with the transpose coefficient and diagonal term explicit. -/
theorem scalar_covariance_error_channels {d N : ℕ} (P : Pencil k d)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) :
    physicalScalarTrace (N:ℂ)⁻¹ (W.actualCovarianceError P N G*G)=
      ((2-β.value)/β.value)*P.scalarTransposeContraction G +
        W.scalarDiagonalCorrection P G := by
  have hd : (fun a b : Fin N => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin N)) := Subsingleton.elim _ _
  cases β with
  | one =>
    simp only [actualCovarianceError,ite_true,Finset.sum_mul,map_sum]
    have hr (r : Fin k) := scalar_real_covariance_error (N:ℂ)⁻¹ (P.K r)
      (fun i => (W.diagonalVarianceProfile N r i:ℂ)) G
    simp only [hd] at hr
    simp_rw [hr]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,
      Pencil.scalarTransposeContraction,scalarDiagonalCorrection,Beta.value]
    ring
  | two =>
    simp only [actualCovarianceError,reduceCtorEq,ite_false,Finset.sum_mul,map_sum]
    have hr (r : Fin k) := scalar_complex_covariance_error (N:ℂ)⁻¹ (P.K r)
      (fun i => (W.diagonalVarianceProfile N r i:ℂ)) G
    simp only [hd] at hr
    simp_rw [hr]
    simp only [←Finset.mul_sum,Pencil.scalarTransposeContraction,scalarDiagonalCorrection,Beta.value]
    norm_num

end WignerInput
end PolynomialWigner
