import PolynomialWigner_Paper.SchwingerDyson
import PolynomialWigner_Paper.LoopBridge
import PolynomialWigner.LoopPolynomialGrowth

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000


variable {ξ Y H J : ℝ}

def loopLoss (N : ℕ) (Y : ℝ) := (N:ℝ)^((1:ℝ)/10)*Y + tenth N

theorem lossBound (hn : 0 < N) (hy : 0 ≤ Y) :
    Real.sqrt Y + Y + tenth N ≤ 2 * loopLoss N Y := by
  have ht := tenthPos hn
  have hr : 1 ≤ (N:ℝ)^((1:ℝ)/10) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hi : (N:ℝ)^((1:ℝ)/10) * tenth N = 1 := by
    rw [tenth,←Real.rpow_add (by positivity : 0 < (N:ℝ))]
    norm_num
  have he : Real.sqrt Y ≤ (N:ℝ)^((1:ℝ)/10)*Y + tenth N := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,←mul_assoc,mul_comm (tenth N) ((N:ℝ)^((1:ℝ)/10)),hi,one_mul]
    nlinarith [sq_nonneg (Real.sqrt Y-tenth N), Real.sq_sqrt hy]
  unfold loopLoss
  linarith [le_mul_of_one_le_left hy hr]

theorem boundBoth (hn : 0 < N) (hy : 0 ≤ Y) (hx : 0 < ξ) :
    let A := (N:ℝ)^(2*ξ)*(2*loopLoss N Y)
    (N:ℝ)^(2*ξ)*(Real.sqrt Y + tenth N) ≤ A ∧ corrRate N ξ Y ≤ A := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have ha := Real.one_le_rpow hn' (by positivity : 0 ≤ 2*ξ)
  have ht := tenthPos hn
  constructor
  · exact mul_le_mul_of_nonneg_left ((add_le_add_right (le_add_of_nonneg_right hy) (tenth N)).trans (lossBound hn hy))
      (zero_le_one.trans ha)
  apply le_trans _ (mul_le_mul_of_nonneg_left (lossBound hn hy) (zero_le_one.trans ha))
  rw [mul_add,mul_add,corrRate]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (Real.sqrt_nonneg _))
    (le_mul_of_one_le_left hy ha)) ?_
  rw [tenth,←Real.rpow_add (by positivity : 0 < (N:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

theorem scalarError {n : ℕ} (β : Beta) (x : Fin N → ℝ) (center : ℝ) (w : ℂ)
    (v : Fin n → ℂ) (c Q T : ℂ) (I : Fin n → ℂ) {A B U : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 1 ≤ U)
    (hq : ‖Q-c*(microscopicResolvent x center w^2+1)‖ ≤ A)
    (ht : β=.one → ‖T-c*resolventDerivative x w‖ ≤ B)
    (hi : ∀ j, ‖I j-c*interaction x w (v j)‖ ≤ B)
    (hs : ∀ j, ‖microscopicResolvent x center (v j)‖ ≤ U) :
    ‖scalarLoopExpression β Q T (fun j => 2/β.value * I j)
        (fun j => microscopicResolvent x center (v j)) - c*loopIntegrand β x center w v‖ ≤
      (2+n:ℝ)*(A+2*B)*U^n := by
  rw [scalar_loop_error_identity]
  have h1 : ‖(Q-c*(microscopicResolvent x center w^2+1))+
      ((2-β.value)/β.value)*(T-c*resolventDerivative x w)‖ ≤ A+2*B := by
    apply (norm_add_le _ _).trans
    apply add_le_add hq
    cases β
    · norm_num [Beta.value]
      exact (ht rfl).trans (show B ≤ 2*B by linarith)
    · simp [Beta.value,hb]
  have h2 (j) : ‖2/β.value * I j - c*(2/β.value)*interaction x w (v j)‖ ≤ A+2*B := by
    rw [show 2/β.value * I j - c*(2/β.value)*interaction x w (v j) =
      2/β.value * (I j-c*interaction x w (v j)) by ring,norm_mul]
    exact le_add_of_nonneg_of_le ha (mul_le_mul (by cases β <;> norm_num [Beta.value])
      (hi j) (norm_nonneg _) (by norm_num))
  have h := scalarLoopExpression_bound β _ 0 _ _ _ _ (by positivity : 0 ≤ A+2*B)
    hu h1 (by simpa using (show 0 ≤ A+2*B by positivity)) h2 hs
  rw [scalarLoopExpression,mul_zero,add_zero] at h
  exact h

#print axioms scalarError
end PolynomialWigner.Paper45
