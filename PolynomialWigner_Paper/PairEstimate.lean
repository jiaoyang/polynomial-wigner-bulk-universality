import PolynomialWigner_Paper.PairResidual

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def pairCost (P : Pencil k d) (L B J K : ℝ) :=
  K*(L + 2*L*varianceCost P*B + L*J + 2*dimC d)

theorem pairEstimate (H : TwoPoint D E r h K) (a : Pair E r h γ N z w)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hn : 0 < N)
    (hu : IsUnit (P.evaluate z X)) (ht : IsUnit (P.evaluate w X))
    {A T : InternalMatrix d} (hA : ‖A‖ ≤ 1) (hT : IsSolution D z w A T)
    {L B J x : ℝ} (hM : ‖D.M z‖ ≤ L)
    (hg : ‖mean (P.physicalResolvent z X) - D.M z‖ ≤ x*rho N (height z w))
    (hf : ‖mean (P.physicalResolvent w X) - D.M w‖ ≤ x*rho N (height z w))
    (hy : ‖mean (P.physicalTwoResolvent z w X A)‖ ≤ B/height z w)
    (hs : ‖source P X z w A‖ ≤ J*x*psi N (height z w)) :
    ‖mean (P.physicalTwoResolvent z w X A)-T‖ ≤ pairCost P L B J K*x*psi N (height z w) := by
  let Y := mean (P.physicalTwoResolvent z w X A)
  let t := x*rho N (height z w)
  have hL := (norm_nonneg _).trans hM
  have hx : 0 ≤ t := (norm_nonneg _).trans hg
  have he := a.heightPos
  have he' := a.heightLe.trans H.valid.2.2.1
  have hk := H.positive
  have hd := dimC_pos (d:=d)
  have hid : x*psi N (height z w) = t / height z w := by
    unfold t psi rho
    ring
  have hr : ‖P.stability (D.M z) (D.M w) (Y-T)‖ ≤
      (L + 2*L*varianceCost P*B + L*J)*(t/height z w) := by
    rw [mul_assoc J,hid] at hs
    unfold Y
    rw [(defectIdentities D X hn z w a.band.left hu A T hT).2]
    apply (norm_add_le _ _).trans
    apply (add_le_add (residualBound (P:=P) hM hA hg hf hy) (prodNorm hM hs)).trans
    have hm := mul_le_mul_of_nonneg_left (le_div_self hx he he') hL
    change L*t + 2*L*varianceCost P*t*(B/height z w) + L*(J*(t/height z w)) ≤ _
    apply le_trans (add_le_add (add_le_add hm le_rfl) le_rfl)
    exact le_of_eq (by ring)
  rw [mul_assoc,hid,pairCost,mul_assoc,add_mul]
  by_cases hp : 0 < z.im*w.im
  · have hb := H.inverse z w a.band (Y-T)
    rw [if_pos hp] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hr.trans (le_add_of_nonneg_right
      (by positivity))) hk.le)
  · have hb := mixedTraceError H a.band hp X hu ht hA hT hg hf
    rw [mul_div_assoc] at hb
    exact (H.traceBound z w a.band (Y-T)).trans (mul_le_mul_of_nonneg_left
      (add_le_add hr hb) hk.le)

theorem oneError {η x : ℝ} {U : InternalMatrix d}
    (he : 0 < η) (hn : 0 < N) (hx : 0 ≤ x) (hle : η ≤ |z.im|)
    (hu : ‖U‖ ≤ x/((N:ℝ)*|z.im|)) : ‖U‖ ≤ x*rho N η := by
  rw [rho,← mul_div_assoc,mul_one]
  exact hu.trans (div_le_div_of_nonneg_left hx (by positivity)
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)))

#print axioms pairEstimate
end PolynomialWigner.Paper45
