import PolynomialWigner_Paper.MeanRates

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

theorem leadingZero (W : WignerInput k β Ω μ) (z : ℂ) (A B : InternalMatrix d) (L : PairMatrix d N) :
    leading W P z A B 0 0 L = correction W P A B L := by
  simp [leading,powers,powerTerm,stepTerm,powerStep]

theorem correctionNonneg {M V : ℝ} (P : Pencil k d) (hc : 1 ≤ C) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    0 ≤ correctionCost P C M V := by
  have := dimC_pos (d:=d)
  have := varCostPos P
  have := chainConstant_pos (d:=d) hc
  unfold correctionCost
  positivity

theorem Strong.correctionBound (W : WignerInput k β Ω μ) {ω : Ω} {x F M V : ℝ}
    (g : Strong D E r h γ C F x (fun i => W.X N i ω)) (a : Pair E r h γ N z w)
    (hf : 0 ≤ F) (hx : 1 ≤ x) (hv : 0 ≤ V) (hv' : ∀ r i, W.diagonalVarianceProfile N r i ≤ V)
    {A B : InternalMatrix d} (ha : Test D z.re A) (hb : ‖B‖ ≤ M) :
    ‖leadingAt W P z w A B N 0 0 ω‖ ≤
      (correctionCost P C M V * Real.sqrt F)*x*threeRates N (height z w) := by
  let X := fun i => W.X N i ω
  let L := pencils P z w X
  have hg := g.points z w a
  have hc := correctionNonneg P (hg false).const ((norm_nonneg _).trans hb) hv
  have he := a.heightPos
  have hp : 0 ≤ psi N (height z w) := by unfold psi; positivity
  have hx' := zero_le_one.trans hx
  have ht := rates g.pos he (hg false).small
  have hy : bHS (pairBlock (invs L) A) ≤
      Real.sqrt (F*x*(N:ℝ)/height z w ^2*(1+psi N (height z w))) := by
    have h := (blockEnergy _).trans (Real.sqrt_le_sqrt (g.hs z w a A ha))
    simp only [fullPair,map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply] at h
    exact h
  rw [leadingAt,leadingZero,input,W.hermitianMatricesFromEntries_entryTuple]
  apply (correctionHS W P A B L hg hb hv hv').trans
  rw [mul_assoc (correctionCost _ _ _ _) _ (Real.sqrt _),mul_assoc (correctionCost _ _ _ _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans
      (sqrtPairRate g.pos he hx hf)) hc)
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using ht.both) hx')
    (Real.sqrt_nonneg _)) hc

#print axioms Strong.correctionBound
end PolynomialWigner.Paper45
