import PolynomialWigner.ConditionRRectangle

noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {E : ℝ}

def RegularRectangleControl.restrict (R : RegularRectangleControl D E)
    (δ : ℝ) (hδ : 0 < δ) (hδR : δ ≤ R.width) : RegularRectangleControl D E where
  width := δ
  width_pos := hδ
  bound := R.bound
  bound_pos := R.bound_pos
  lipschitz := R.lipschitz
  lipschitz_pos := R.lipschitz_pos
  inverseConstant := R.inverseConstant
  inverseConstant_pos := R.inverseConstant_pos
  pencilConstant := R.pencilConstant
  pencilConstant_pos := R.pencilConstant_pos
  regular := by
    intro t H ht hH z hz
    exact R.regular t H ht hH z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  lip := by
    intro t H ht z hz w hw
    exact R.lip t H ht z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
      w ⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,hw.2⟩

theorem RegularRectangleControl.exists_sharp_radius (R : RegularRectangleControl D E) :
    ∃r : ℝ,0 < r ∧ r ≤ 1 ∧ (d+1:ℝ)^2*r*R.inverseConstant ≤ 1/2 ∧
      (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*r ≤ 1/2 := by
  let C := 1+(d+1:ℝ)^2*R.inverseConstant+
    R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖
  have hC : 0 < C := by
    dsimp [C]
    have h := R.inverseConstant_pos
    have h' := R.bound_pos
    positivity
  refine ⟨1/(2*C),by positivity,?_,?_,?_⟩
  all_goals
    have h₁ : 0 ≤ (d+1:ℝ)^2*R.inverseConstant := by have h:=R.inverseConstant_pos; positivity
    have h₂ : 0 ≤ R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖ := by have h:=R.bound_pos; positivity
    have hden : 0 < 2*C := by positivity
  · apply (div_le_iff₀ hden).mpr
    dsimp [C]
    linarith
  · have hh : ((d+1:ℝ)^2*R.inverseConstant)/(2*C) ≤ 1/2 := by
      apply (div_le_iff₀ hden).mpr
      dsimp [C]
      linarith
    convert hh using 1 <;> ring
  · rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    dsimp [C]
    linarith

end PolynomialWigner
