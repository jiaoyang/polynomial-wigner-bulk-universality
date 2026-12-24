import PolynomialWigner.ProjectedStability
import PolynomialWigner.BoundaryAnalytic
import PolynomialWigner_Paper.PairTargets

/-! Lemma 3.7(v) and an exact formula controlling the distinguished coordinate
for arbitrary right-hand sides. The transpose is for the bilinear trace form. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 900000
variable {k d : ℕ} {P : Pencil k d}

def divided (D : DysonData P) (z w : ℂ) :=
  if z = w then deriv D.M z else (z-w)⁻¹ • (D.M z - D.M w)

theorem divided_symm (D : DysonData P) (z w : ℂ) : divided D z w = divided D w z := by
  by_cases h : z = w
  · rw [h]
  rw [divided,divided,if_neg h,if_neg (Ne.symm h),← neg_sub z w,← neg_sub (D.M z) (D.M w),
    inv_neg, neg_smul,smul_neg,neg_neg]

theorem dysonSub (D : DysonData P) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    D.M z - D.M w = D.M z * ((z-w) • distinguished d + P.variance (D.M z-D.M w)) * D.M w := by
  have hs : P.variance (D.M z - D.M w) = P.variance (D.M z) - P.variance (D.M w) :=
    map_sub (varianceMap P.K) _ _
  have he := inverse_difference (D.M z)⁻¹ (D.M w)⁻¹ (D.M z) (D.M w)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz)))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w hw)))
  rw [D.dyson z hz,D.dyson w hw,Pencil.constant,Pencil.constant] at he
  rw [hs,sub_smul]
  refine he.trans ?_
  congr 2
  abel

theorem dividedEquation (D : DysonData P) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (ha : DifferentiableAt ℂ D.M z) :
    divided D z w = D.M z * (distinguished d + P.variance (divided D z w)) * D.M w := by
  by_cases h : z = w
  · subst w
    have he := dyson_derivative_equation D hz ha.hasDerivAt
    rw [Pencil.stability,sub_eq_iff_eq_add] at he
    rw [divided,if_pos rfl,Matrix.mul_add,Matrix.add_mul]
    exact he
  rw [divided,if_neg h]
  have hs : P.variance ((z-w)⁻¹ • (D.M z-D.M w)) =
      (z-w)⁻¹ • P.variance (D.M z-D.M w) := map_smul (varianceMap P.K) _ _
  rw [hs]
  conv_lhs => rw [dysonSub D z w hz hw]
  rw [← Matrix.smul_mul,← Matrix.mul_smul,smul_add,inv_smul_smul₀ (sub_ne_zero.mpr h)]

def transposeB (P : Pencil k d) (M N : InternalMatrix d) :=
  transposedStability (varianceMap P.K) M N

theorem dualEquation (M N X Y : InternalMatrix d)
    (he : Y = N * (X + P.variance Y) * M) :
    transposeB P M N (X + P.variance Y) = X := by
  change X + P.variance Y - P.variance (N * (X + P.variance Y) * M) = X
  rw [← he,add_sub_cancel_right]

theorem traceControlIdentity (D : DysonData P) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (ha : DifferentiableAt ℂ D.M w) (T : InternalMatrix d) :
    trace (distinguished d * T) =
      trace (P.stability (D.M z) (D.M w) T * (distinguished d + P.variance (divided D z w))) := by
  rw [divided_symm D z w]
  have he := dividedEquation D w z hw hz ha
  have ht := stability_trace_adjoint (varianceMap P.K) (varianceMap_trace_symmetry P.K)
    (D.M z) (D.M w) T (distinguished d + P.variance (divided D w z))
  change _ = trace (T * transposeB P _ _ _) at ht
  rw [dualEquation _ _ _ _ he,Matrix.trace_mul_comm T] at ht
  exact ht.symm

theorem traceIdentity (D : DysonData P) (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (ha : DifferentiableAt ℂ D.M w) (A T : InternalMatrix d) (h : IsSolution D z w A T) :
    trace (distinguished d * T) = trace (A * divided D z w) := by
  rw [traceControlIdentity D z w hz hw ha,show P.stability _ _ T = _ from h,divided_symm D z w]
  have he := dividedEquation D w z hw hz ha
  conv_rhs => rw [he]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (D.M z)]
  simp only [Matrix.mul_assoc]

#print axioms traceIdentity
end PolynomialWigner.Paper45
