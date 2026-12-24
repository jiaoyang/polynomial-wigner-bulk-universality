import PolynomialWigner_Paper.GridEvent
import PolynomialWigner.RegularCoordinateExpansion

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {p : NCPolynomial k}
set_option maxHeartbeats 850000

def sourceMap (T : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z w : ℂ) :
    InternalMatrix d →ₗ[ℂ] InternalMatrix d :=
  let G := T.physicalResolvent z X
  let H := T.physicalResolvent w X
  let U := physicalLiftLinearMap (m:=Fin (d+1)) N
  let F := (LinearMap.mulRight ℂ H).comp ((LinearMap.mulLeft ℂ G).comp U)
  let tr := (N:ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℂ (InternalMatrix d)
  let V := U.comp ((varianceMap T.K).comp tr)
  tr.comp (((LinearMap.mulLeft ℂ (T.physicalRandomPart X)).comp F -
    (LinearMap.mulLeft ℂ (V G)).comp F) - (LinearMap.mulRight ℂ H).comp (V.comp F))

theorem sourceMap_apply (T : Pencil k d) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (z w : ℂ) (A : InternalMatrix d) : sourceMap T X z w A = mean (underTwo T X z w A) := rfl

theorem basicBound (T : InternalMatrix d) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a, ‖trace (T * basic a)‖ ≤ b) : ‖T‖ ≤ blockConstant d * b := by
  apply (opNorm_le _).trans
  apply mul_le_mul_of_nonneg_left _ blockConstant_nonneg
  apply maxEntry_le_of_bound _ b hb
  intro i j
  simpa only [basic,trace_mul_comm T,trace_coordinate_matrix] using h (j,i)

theorem testBound (F : InternalMatrix d →ₗ[ℂ] InternalMatrix d) {b : ℝ}
    (h : ∀ a, ‖F (basic a)‖ ≤ b) (A : InternalMatrix d) (ha : ‖A‖ ≤ 1) :
    ‖F A‖ ≤ dimC d * (dimC d * b) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_stdBasisMatrix A]
  have hh (i j : Fin (d+1)) : ‖F (stdBasisMatrix i j (A i j))‖ ≤ b := by
    have he : stdBasisMatrix i j (A i j) = A i j • basic (i,j) := by
      rw [basic,Matrix.smul_stdBasisMatrix,smul_eq_mul,mul_one]
    rw [he,map_smul,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((entry_op _ _ _).trans ha)).trans (h _)
  simp only [map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh i j))
  simp only [dimC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_rfl

#print axioms sourceMap_apply
end PolynomialWigner.Paper45
