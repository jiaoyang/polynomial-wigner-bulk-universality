import PolynomialWigner_Paper.SignPairs
import PolynomialWigner_Paper.Ordinary

/-! The regular estimate for the bilinear transpose, and comparison with
the Euclidean operator norm. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix
open scoped Matrix
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {z w : ℂ} {E r h C L : ℝ}
set_option maxHeartbeats 1200000

section Euclidean
open scoped Matrix.L2OpNorm

def op (T : InternalMatrix d) : ℝ := ‖T‖

theorem op_nonneg (T : InternalMatrix d) : 0 ≤ op T := norm_nonneg T

theorem entry_op (T : InternalMatrix d) (i j : Fin (d+1)) : ‖T i j‖ ≤ op T := by
  let e := EuclideanSpace.equiv (Fin (d+1)) ℂ
  let v := e.symm (Pi.single j 1)
  have hv : ‖v‖ = 1 := by
    change ‖(WithLp.equiv 2 (Fin (d+1) → ℂ)).symm (Pi.single j 1)‖ = 1
    rw [PiLp.norm_equiv_symm_single,norm_one]
  have he := Matrix.l2_opNorm_mulVec T v
  rw [hv,mul_one] at he
  have hh := (PiLp.norm_apply_le _ i).trans he
  have hx : e v = Pi.single j 1 := e.apply_symm_apply _
  change ‖(T *ᵥ e v) i‖ ≤ _ at hh
  rw [hx,Matrix.mulVec_single_one] at hh
  exact hh
end Euclidean

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem max_le_op (T : InternalMatrix d) : ‖T‖ ≤ op T :=
  (Matrix.norm_le_iff (op_nonneg T)).mpr (entry_op T)

theorem op_le_max (T : InternalMatrix d) : op T ≤ blockConstant d * ‖T‖ := opNorm_le T

theorem stableBijective {B : InternalMatrix d → InternalMatrix d} (h : StableWithBound B C) :
    Function.Bijective B := by
  obtain ⟨Q,hl,hr,_⟩ := h
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse Q B from hl),
    Function.RightInverse.surjective (show Function.RightInverse Q B from hr)⟩

theorem dualBijective (M N : InternalMatrix d) (h : Function.Bijective (P.stability N M)) :
    Function.Bijective (transposeB P M N) := by
  have hs : Function.Surjective (transposeB P M N) := by
    intro X
    obtain ⟨Y,hy⟩ := h.surjective (N * X * M)
    refine ⟨X + P.variance Y,dualEquation _ _ _ _ ?_⟩
    rw [Pencil.stability,sub_eq_iff_eq_add] at hy
    rw [Matrix.mul_add,Matrix.add_mul]
    exact hy
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

def dualConstant (P : Pencil k d) (C L : ℝ) :=
  1 + ‖P.varianceCLM‖ * regularConstant d C L

theorem regularDual (H : UniformControl D E r h C L) (a : InBand E r h z w)
    (ha : DifferentiableAt ℂ D.M z) (X T : InternalMatrix d)
    (hr : trace (hermitianImag (dysonBoundaryValue D z.re) * X) = 0)
    (hs : transposeB P (D.M z) (D.M w) T = X) :
    ‖T‖ ≤ dualConstant P C L * ‖X‖ := by
  let Y := D.M w * T * D.M z
  have he : T = X + P.variance Y := sub_eq_iff_eq_add.mp hs
  have hy : IsSolution D w z X Y := by
    change Y - D.M w * P.variance Y * D.M z = _
    rw [sub_eq_iff_eq_add, ← Matrix.add_mul, ← Matrix.mul_add, ← he]
  rw [a.re] at hr
  have hb := signedRegular H a.swap ha X Y hr hy
  have ht : ‖P.variance Y‖ ≤ ‖P.varianceCLM‖ * (regularConstant d C L * ‖X‖) :=
    (P.varianceCLM.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [he,dualConstant,add_mul,one_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ht)

theorem upToTrace (H : UniformControl D E r h C L) (a : InBand E r h z w)
    (T : InternalMatrix d) :
    ‖T‖ ≤ L * (‖P.stability (D.M z) (D.M w) T‖ + ‖trace (distinguished d * T)‖) := by
  have ht := signedControl H a T
  split at ht
  · rw [zero_mul,norm_zero] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_nonneg _)) H.stability.le)
  · rwa [one_mul] at ht

#print axioms regularDual
#print axioms dualBijective
end PolynomialWigner.Paper45
