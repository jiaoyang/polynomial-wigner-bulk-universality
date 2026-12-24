import PolynomialWigner_Paper.SourceVariation
import PolynomialWigner_Paper.BasisEvent

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {p : NCPolynomial k} {E r γ ε C : ℝ}
set_option maxHeartbeats 1200000

theorem Pair.heightPos {z w : ℂ} {t : ℝ} (h : Pair E r t γ N z w) : 0 < height z w :=
  lt_min (abs_pos.mpr h.2.2.1) (abs_pos.mpr h.2.2.2.1)

theorem Pair.heightLe {z w : ℂ} {t : ℝ} (h : Pair E r t γ N z w) : height z w ≤ t :=
  (min_le_left _ _).trans h.2.2.2.2.2.1

theorem psiCompare {η θ : ℝ} (hn : 0 < N) (he : 0 < η) (ht : 0 < θ) (h : η ≤ 2*θ) :
    psi N θ ≤ 4*psi N η := by
  unfold psi
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le h 2)
    (Nat.cast_nonneg N)).trans_eq (by ring)

theorem spacingLe {η : ℝ} (hn : 0 < N) (he : 0 < η) (hu : η ≤ 1) :
    (N:ℝ)^4 * spacing N ≤ psi N η := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  apply le_trans _ ((invN_le_gainRate N he hu).trans (gainRate_le he hu N))
  rw [spacing,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),show 10 = 1+9 by rfl,pow_add,
    pow_one,inv_mul_cancel_left₀ (by positivity)]
  exact pow_le_pow_right₀ hn' (by decide)

theorem gridSource (W : WignerInput k β Ω μ) (hp : P.Realizes p) (hn : 0 < N)
    (z w : ℂ) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (ε : ℝ) (ω : Ω)
    (h : ∀ a b : MatrixIndex d,
      ‖Yobs W P N z w (basic a) (basic b) ω‖ ≤ (N:ℝ)^ε * psi N (height z w))
    (A : InternalMatrix d) (ha : ‖A‖ ≤ 1) :
    ‖source P (fun l => W.X N l ω) z w A‖ ≤
      dimC d * (dimC d * (blockConstant d * ((N:ℝ)^ε * psi N (height z w)))) := by
  apply testBound (sourceMap P (fun l => W.X N l ω) z w) _ A ha
  intro a
  apply basicBound _ (mul_nonneg (Real.rpow_nonneg (by positivity) _) (psiPos hn hz hw).le)
  intro b
  specialize h a b
  rw [yOriginal W P z w _ _ hp hz,projectMean] at h
  exact h

def meshCost (P : Pencil k d) (E r C : ℝ) :=
  |sourceCost P C (spectralCap P E r 1)| + dimC d*(dimC d*(blockConstant d*4))

theorem transferBound {x y : InternalMatrix d} {η θ K : ℝ}
    (hn : 0 < N) (he : 0 < η) (hu : η ≤ 1) (ht : 0 < θ) (hc : η ≤ 2*θ) (hε : 0 < ε)
    (h : Variation N 3 K x y)
    (hy : ‖y‖ ≤ dimC d * (dimC d * (blockConstant d * ((N:ℝ)^ε * psi N θ)))) :
    ‖x‖ ≤ (|K| + dimC d*(dimC d*(blockConstant d*4))) * (N:ℝ)^ε * psi N η := by
  have hd := dimC_pos (d:=d)
  have hb := blockConstant_nonneg (d:=d)
  have hh : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hi := spacingLe hn he hu
  have hj := psiCompare hn he ht hc
  have hf := norm_add_le (x-y) y
  rw [sub_add_cancel] at hf
  apply hf.trans
  rw [add_mul,add_mul]
  apply add_le_add
  · apply h.dif.trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul (le_abs_self _) (hi.trans (le_mul_of_one_le_left
      ((mul_nonneg (by positivity) (spacing_nonneg N)).trans hi) hh))
      (mul_nonneg (by positivity) (spacing_nonneg N)) (abs_nonneg _)
  apply hy.trans
  apply le_trans _ (show dimC d * (dimC d * (blockConstant d * ((N:ℝ)^ε * (4*psi N η)))) =
    _ by ring).le
  gcongr

#print axioms transferBound
end PolynomialWigner.Paper45
