import PolynomialWigner_Paper.SourceEvent
import PolynomialWigner_Paper.TwoPoint
import PolynomialWigner.NonregularResolventCoordinate

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

def residual (P : Pencil k d) (M A U V Y : InternalMatrix d) :=
  M*A*V + M*P.variance U*Y + M*P.variance Y*V

theorem prodNorm {a b : ℝ} {A B : InternalMatrix d} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem varCostPos (P : Pencil k d) : 0 ≤ varianceCost P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem residualBound {M A U V Y : InternalMatrix d} {L x y : ℝ}
    (hM : ‖M‖ ≤ L) (hA : ‖A‖ ≤ 1) (hu : ‖U‖ ≤ x) (hv : ‖V‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖residual P M A U V Y‖ ≤ L*x + 2*L*varianceCost P*x*y := by
  have vu := (varianceBound P U).trans (mul_le_mul_of_nonneg_left hu (varCostPos P))
  have vy := (varianceBound P Y).trans (mul_le_mul_of_nonneg_left hy (varCostPos P))
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (prodNorm (prodNorm hM hA) hv) (prodNorm (prodNorm hM vu) hy)))
    (prodNorm (prodNorm hM vy) hv)).trans_eq (by ring))

theorem Pair.band (hz : Pair E r h γ N z w) : InBand E r h z w :=
  ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hz.2.2.2.2.2.1,hz.2.2.2.2.2.2⟩

theorem mixedTraceError (H : TwoPoint D E r h K) (a : InBand E r h z w)
    (hs : ¬ 0 < z.im*w.im) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hu : IsUnit (P.evaluate z X)) (ht : IsUnit (P.evaluate w X))
    {A T : InternalMatrix d} (hA : ‖A‖ ≤ 1) (hT : IsSolution D z w A T)
    {x : ℝ} (hg : ‖mean (P.physicalResolvent z X) - D.M z‖ ≤ x)
    (hf : ‖mean (P.physicalResolvent w X) - D.M w‖ ≤ x) :
    ‖trace (distinguished d * (mean (P.physicalTwoResolvent z w X A) - T))‖ ≤
      2 * dimC d * x / height z w := by
  obtain ⟨hne,hd⟩ := mixedDistance a hs
  let U := mean (P.physicalResolvent z X) - D.M z
  let V := mean (P.physicalResolvent w X) - D.M w
  have he : trace (distinguished d * (mean (P.physicalTwoResolvent z w X A) - T)) =
      trace (A*(U-V))/(z-w) := by
    rw [Matrix.mul_sub,trace_sub,P.distinguished_spectral_difference X _ A z w hu ht hne,
      H.identity z w a A T hT,divided,if_neg hne,Matrix.mul_smul,trace_smul]
    simp only [U,V,Matrix.mul_sub,trace_sub,smul_eq_mul,div_eq_mul_inv,mean]
    ring
  have hx : 0 ≤ x := (norm_nonneg _).trans hg
  have hdim := dimC_pos (d:=d)
  have hh : 0 < height z w := lt_min (abs_pos.mpr a.left) (abs_pos.mpr a.right)
  rw [he,norm_div,hd]
  refine div_le_div₀ (by positivity) ?_ hh ((min_le_left _ _).trans
    (le_add_of_nonneg_right (abs_nonneg _)))
  exact (normTraceOp _).trans ((mul_le_mul_of_nonneg_left
    (prodNorm hA ((norm_sub_le U V).trans (add_le_add hg hf))) hdim.le).trans_eq (by ring))

#print axioms mixedTraceError
end PolynomialWigner.Paper45
