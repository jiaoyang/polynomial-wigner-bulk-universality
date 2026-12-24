import PolynomialWigner_Paper.MeanRest
import PolynomialWigner_Paper.MeanRates

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def restCost (P : Pencil k d) (L K : ℝ) :=
  dimC d * (L + 2*L*varianceCost P*(K+1)) * K

theorem restNonneg (P : Pencil k d) {L : ℝ} (hl : 0 < L) (hk : 0 < K) :
    0 ≤ restCost P L K := by
  have := dimC_pos (d:=d)
  have := varCostPos P
  unfold restCost
  positivity

theorem dualSolve (H : TwoPoint D E r h K) (a : InBand E r h z w)
    {U : InternalMatrix d} (hu : Test D z.re U) :
    ∃ V : InternalMatrix d, transposeB P (D.M z) (D.M w) V = U ∧ ‖V‖ ≤ K := by
  obtain ⟨hb,h⟩ := H.dual z w a
  obtain ⟨V,hv⟩ := hb.2 U
  exact ⟨V,hv,(h U V hu.2 hv).trans (mul_le_of_le_one_right H.positive.le hu.1)⟩

theorem restIdentity (W : WignerInput k β Ω μ) {p : NCPolynomial k} (hp : P.Realizes p)
    {ω : Ω} (hn : 0 < N) (hz : z.im ≠ 0) {A T U V : InternalMatrix d}
    (ht : IsSolution D z w A T) (hv : transposeB P (D.M z) (D.M w) V = U) :
    let X := fun i => W.X N i ω
    rest W P N z w A T U (V*D.M z) ω = trace (residual P (D.M z) A
      (mean (P.physicalResolvent z X)-D.M z) (mean (P.physicalResolvent w X)-D.M w)
      (mean (P.physicalTwoResolvent z w X A))*V) := by
  intro X
  have hu : IsUnit (P.evaluate z X) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (hp N _ _ (W.hermitian N · ω) hz).1)
  have he := stability_trace_adjoint (varianceMap P.K) (varianceMap_trace_symmetry P.K)
    (D.M z) (D.M w) (error W P N z w A T ω) V
  change trace (P.stability (D.M z) (D.M w)
    (mean (P.physicalTwoResolvent z w X A)-T) * V) =
      trace (error W P N z w A T ω * transposeB P (D.M z) (D.M w) V) at he
  rw [hv,(defectIdentities D X hn z w hz hu A T ht).2,Matrix.add_mul,trace_add] at he
  have hh (F : InternalMatrix d) : trace (D.M z*F*V) = trace (F*(V*D.M z)) := by
    rw [Matrix.mul_assoc,trace_mul_comm (D.M z),Matrix.mul_assoc]
  rw [rest,← he,yOriginal W _ _ _ _ _ hp hz,projectMean,hh]
  exact add_sub_cancel_right _ _

theorem restScale {η x L t : ℝ} (hr : Rates N η t) (hl : 0 < L) (hk : 0 < K) (hx : 1 ≤ x) :
    L*(x*rho N η) + 2*L*varianceCost P*(x*rho N η)*(K+x*psi N η) ≤
      (L + 2*L*varianceCost P*(K+1))*x^2*t := by
  have hx' := zero_le_one.trans hx
  have hv := varCostPos P
  have hh : x*rho N η ≤ x^2*t :=
    (mul_le_mul_of_nonneg_left hr.first hx').trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hr.pos)
  have hp : x*rho N η*(K+x*psi N η) ≤ (K+1)*x^2*t := by
    have ht := mul_le_mul_of_nonneg_left hr.product (sq_nonneg x)
    linarith only [mul_le_mul_of_nonneg_right hh hk.le,ht]
  rw [mul_assoc (2*L*varianceCost P)]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hh hl.le)
    (mul_le_mul_of_nonneg_left hp (by positivity)))
  exact le_of_eq (by ring)

theorem Good.restBound (W : WignerInput k β Ω μ) {p : NCPolynomial k} (hp : P.Realizes p)
    {ω : Ω} {x L : ℝ} (g : Good D E r h γ C x (fun i => W.X N i ω))
    (H : TwoPoint D E r h K) (a : Pair E r h γ N z w) (hx : 1 ≤ x)
    (hl : 0 < L) (hm : ‖D.M z‖ ≤ L) {A T U V : InternalMatrix d}
    (ha : Test D z.re A) (ht : IsSolution D z w A T)
    (hv : transposeB P (D.M z) (D.M w) V = U) (hv' : ‖V‖ ≤ K) :
    ‖rest W P N z w A T U (V*D.M z) ω‖ ≤ restCost P L K * x^2 * threeRates N (height z w) := by
  have hf := g.first w z a.swap
  rw [height_swap z w] at hf
  have h0 := residualBound (P:=P) hm ha.1 (g.first z w a) hf (g.regularBound H a ha)
  have hb := h0.trans (restScale (rates g.pos a.heightPos (g.points z w a false).small)
    hl H.positive hx)
  rw [restIdentity W hp g.pos a.band.left ht hv]
  apply (normTraceOp _).trans
  apply (mul_le_mul_of_nonneg_left (prodNorm hb hv') dimC_pos.le).trans_eq
  unfold restCost
  ring

#print axioms Good.restBound
end PolynomialWigner.Paper45
