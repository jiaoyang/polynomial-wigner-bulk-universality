import PolynomialWigner_Paper.Jets

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N k : ℕ} (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 950000

def rawCost (C M : ℝ) :=
  let D := dimC d
  let V := varianceCost P
  let T := blockConstant d*C
  D*(T*(M*M)) + D*(C*M) + D*(V*C*(T*M)) + D*(V*T*(C*M))

theorem rawBound {C M η : ℝ} (L : PairMatrix d N)
    (h : ∀ s, Point (invs L s) η C)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M) :
    ‖fluctuation P z A B L‖ ≤ rawCost P C M / η := by
  let G := mean (singleBlock (invs L) false)
  let H := mean (singleBlock (invs L) true)
  let Y := mean (pairBlock (invs L) A)
  have hc := zero_le_one.trans (h false).const
  have he := (h false).pos
  have hm := (norm_nonneg _).trans hb
  have hd := dimC_pos (d:=d)
  have hv : 0 ≤ varianceCost P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ht := blockConstant_nonneg (d:=d)
  have h1 : ‖G‖ ≤ C := meanBound _ hc (h false).block
  have h2 : ‖H‖ ≤ C := meanBound _ hc (h true).block
  have hy : ‖Y‖ ≤ blockConstant d*C/η := (pairMean _ A h).trans
    (mul_le_of_le_one_right (by positivity) ha)
  have hu : ‖B*A‖ ≤ M := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hb)
  have hw : ‖B*P.constant z‖ ≤ M*M := (norm_mul_le _ _).trans
    (mul_le_mul hb hz (norm_nonneg _) hm)
  have hf (T U : InternalMatrix d) : ‖trace (T*U)‖ ≤ dimC d*(‖T‖*‖U‖) :=
    (normTraceOp _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hd.le)
  have h0 : dimC d*(C*M) ≤ dimC d*(C*M)/η :=
    le_div_self (by positivity) he (h false).small
  unfold fluctuation
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hf Y _) (hf H _))) (crossBound P B G Y))) (crossBound P B Y H)).trans
  unfold rawCost
  dsimp only
  rw [add_div,add_div,add_div]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · apply le_trans _ (show dimC d*(blockConstant d*C/η*(M*M)) = _ by ring).le
    gcongr
  · apply le_trans _ h0
    gcongr
  · apply le_trans _ (show dimC d*(varianceCost P*C*(blockConstant d*C/η*M)) = _ by ring).le
    gcongr
  · apply le_trans _ (show dimC d*(varianceCost P*(blockConstant d*C/η)*(C*M)) = _ by ring).le
    gcongr

#print axioms rawBound
end PolynomialWigner.Paper45
