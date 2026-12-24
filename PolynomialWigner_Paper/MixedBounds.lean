import PolynomialWigner_Paper.StabilityStrip
import PolynomialWigner.DysonBootstrap

/-! Mixed-height estimates without a residue expansion. The distinguished
trace sees the divided difference exactly. A regular test removes its jump. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 900000
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {z w : ℂ} {C L : ℝ}

theorem trBound (A B : InternalMatrix d) :
    ‖trace (A*B)‖ ≤ (d+1:ℝ)^2 * ‖A‖ * ‖B‖ := by
  calc
    _ ≤ ∑ _ : Fin (d+1), ‖A*B‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => Matrix.norm_entry_le_entrywise_sup_norm _))
    _ = (d+1:ℝ) * ‖A*B‖ := by simp
    _ ≤ (d+1:ℝ) * ((d+1:ℝ) * ‖A‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)
    _ = _ := by ring

def mixedConstant (P : Pencil k d) (C L : ℝ) :=
  L * (2 + (d+1:ℝ)^2 * (2 * ‖distinguished d‖ + ‖P.varianceCLM‖ * (2*C)))

theorem mixedLower (hz : z.im ≠ 0) (hw : w.im ≠ 0) (ha : DifferentiableAt ℂ D.M w)
    (hz' : ‖D.M z‖ ≤ C) (hw' : ‖D.M w‖ ≤ C)
    (hne : z ≠ w) (ht : ‖z-w‖ ≤ 2)
    (hl : 0 < L) (h : Control P (D.M z) (D.M w) 1 L) (T : InternalMatrix d) :
    ‖T‖ ≤ (mixedConstant P C L / ‖z-w‖) * ‖P.stability (D.M z) (D.M w) T‖ := by
  have hn := sub_ne_zero.mpr hne
  let a := ‖z-w‖
  have hp : 0 < a := norm_pos_iff.mpr hn
  let B := P.stability (D.M z) (D.M w) T
  let V := divided D z w
  have hd : a * ‖V‖ ≤ 2*C := by
    change ‖z-w‖ * ‖divided D z w‖ ≤ _
    rw [← norm_smul,divided,if_neg hne,smul_inv_smul₀ hn]
    linarith [norm_sub_le (D.M z) (D.M w)]
  have hb : a * ‖distinguished d + P.variance V‖ ≤
      2 * ‖distinguished d‖ + ‖P.varianceCLM‖ * (2*C) := by
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le).trans
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    apply (mul_le_mul_of_nonneg_left (P.varianceCLM.le_opNorm V) hp.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  have hc := h T
  rw [one_mul,traceControlIdentity D z w hz hw ha] at hc
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  calc
    a * ‖T‖ ≤ a * (L * (‖B‖ + ‖trace (B * (distinguished d + P.variance V))‖)) :=
      mul_le_mul_of_nonneg_left hc hp.le
    _ ≤ a * (L * (‖B‖ + (d+1:ℝ)^2 * ‖B‖ * ‖distinguished d + P.variance V‖)) := by
      gcongr
      exact trBound _ _
    _ = L * (a * ‖B‖ + (d+1:ℝ)^2 * ‖B‖ * (a * ‖distinguished d + P.variance V‖)) := by ring
    _ ≤ L * (2 * ‖B‖ + (d+1:ℝ)^2 * ‖B‖ *
        (2 * ‖distinguished d‖ + ‖P.varianceCLM‖ * (2*C))) := by
      gcongr
    _ = mixedConstant P C L * ‖B‖ := by unfold mixedConstant; ring

theorem regularTrace (A F G : InternalMatrix d) (hne : z ≠ w)
    (hfg : trace (A * (F-G)) = 0)
    (hf : ‖D.M z-F‖ ≤ C^3 * |z.im|) (hg : ‖D.M w-G‖ ≤ C^3 * |w.im|)
    (hd : ‖z-w‖ = |z.im| + |w.im|) :
    ‖trace (A * divided D z w)‖ ≤ (d+1:ℝ)^2 * C^3 * ‖A‖ := by
  have hn := sub_ne_zero.mpr hne
  have ht : trace (A * (D.M z - D.M w)) = trace (A * ((D.M z-F) - (D.M w-G))) := by
    have he : (D.M z-F) - (D.M w-G) = D.M z-D.M w-(F-G) := by abel
    rw [he,Matrix.mul_sub A (D.M z - D.M w),Matrix.trace_sub,hfg,sub_zero]
  rw [divided,if_neg hne, Matrix.mul_smul, Matrix.trace_smul, norm_smul,norm_inv,ht,
    inv_mul_le_iff₀ (norm_pos_iff.mpr hn)]
  refine (trBound _ _).trans ?_
  have he : ‖D.M z - F - (D.M w - G)‖ ≤ C^3 * ‖z-w‖ := by
    rw [hd,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hf hg)
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ (d+1:ℝ)^2 * ‖A‖ by positivity)).trans_eq
  ring

def regularConstant (d : ℕ) (C L : ℝ) := L * ((d+1:ℝ)^2*C^2 + (d+1:ℝ)^2*C^3)

theorem regularSolution (hC : 0 < C) (hl : 0 < L)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) (ha : DifferentiableAt ℂ D.M w)
    (hz' : ‖D.M z‖ ≤ C) (hw' : ‖D.M w‖ ≤ C)
    (A T : InternalMatrix d) (hs : IsSolution D z w A T) (a : ℂ)
    (h : Control P (D.M z) (D.M w) a L)
    (hr : ‖a * trace (A * divided D z w)‖ ≤ (d+1:ℝ)^2 * C^3 * ‖A‖) :
    ‖T‖ ≤ regularConstant d C L * ‖A‖ := by
  have hb : ‖D.M z * A * D.M w‖ ≤ (d+1:ℝ)^2*C^2*‖A‖ := by
    apply (internalMatrix_norm_mul_le _ _).trans
    calc
      _ ≤ (d+1:ℝ) * ((d+1:ℝ)*C*‖A‖) * C := by
        gcongr
        exact (internalMatrix_norm_mul_le _ _).trans (by gcongr)
      _ = _ := by ring
  apply (h T).trans
  rw [traceIdentity D z w hz hw ha A T hs,show P.stability _ _ T = _ from hs]
  exact (mul_le_mul_of_nonneg_left (add_le_add hb hr) hl.le).trans_eq
    (by unfold regularConstant; ring)

#print axioms mixedLower
#print axioms regularSolution
end PolynomialWigner.Paper45
