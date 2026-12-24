import PolynomialWigner.ResolventSpectralNet
import PolynomialWigner.SpectralRectangleGrid

/-! Condition R and physical upper holomorphy give all uniform deterministic
constants used by the finite-rectangle local-law bootstrap. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {P : Pencil k d}

structure RegularRectangleControl (D : DysonData P) (E : ℝ) where
  width : ℝ
  width_pos : 0 < width
  bound : ℝ
  bound_pos : 0 < bound
  lipschitz : ℝ
  lipschitz_pos : 0 < lipschitz
  inverseConstant : ℝ
  inverseConstant_pos : 0 < inverseConstant
  pencilConstant : ℝ
  pencilConstant_pos : 0 < pencilConstant
  regular : ∀t H : ℝ,0 < t→1 ≤ H→∀z∈spectralRectangle (E-width) (E+width) t H,
    ‖D.M z‖ ≤ bound ∧ ‖(D.M z)⁻¹‖ ≤ inverseConstant*H ∧
      StableWithBound (P.stability (D.M z) (D.M z)) bound ∧ ‖P.constant z‖ ≤ pencilConstant*H
  lip : ∀t H : ℝ,0 < t→∀z∈spectralRectangle (E-width) (E+width) t H,
    ∀w∈spectralRectangle (E-width) (E+width) t H,‖D.M z-D.M w‖ ≤ lipschitz*‖z-w‖

 theorem conditionR_regularRectangleControl (D : DysonData P) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) : Nonempty (RegularRectangleControl D E) := by
  obtain ⟨δ,C,hδ,hC,hR⟩ := hR
  obtain ⟨δ',K,hδ',hK,hLip⟩ := conditionR_lipschitz_bound D E ⟨δ,C,hδ,hC,hR⟩ hHol
  let w := min δ δ'/2
  have hw : 0 < w := by dsimp [w]; positivity
  have hwδ : w < δ := by dsimp [w]; have h := min_le_left δ δ'; linarith
  have hwδ' : w < δ' := by dsimp [w]; have h := min_le_right δ δ'; linarith
  have hstrip {t H : ℝ} (ht : 0 < t) {z : ℂ}
      (hz : z∈spectralRectangle (E-w) (E+w) t H) : z∈upperStrip E δ' := by
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,ht.trans_le hz.2.1⟩
  have hnorm {t H : ℝ} (ht : 0 < t) {z : ℂ}
      (hz : z∈spectralRectangle (E-w) (E+w) t H) : ‖z‖ ≤ |E|+w+H := by
    have hre : |z.re| ≤ |E|+w := (abs_le).mpr ⟨by linarith [hz.1.1,neg_abs_le E],by linarith [hz.1.2,le_abs_self E]⟩
    have him : |z.im| ≤ H := by rw [abs_of_pos (ht.trans_le hz.2.1)]; exact hz.2.2
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  refine ⟨{
    width := w
    width_pos := hw
    bound := C
    bound_pos := hC
    lipschitz := K
    lipschitz_pos := hK
    inverseConstant := C*(2+|E|+w)
    inverseConstant_pos := by positivity
    pencilConstant := 1+‖P.K₀‖+(|E|+w+1)*‖distinguished d‖
    pencilConstant_pos := by positivity
    regular := ?_
    lip := ?_ }⟩
  · intro t H ht hH z hz
    have hzR : |z.re-E| < δ := (abs_lt).mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    obtain ⟨hM,hInv,hStable⟩ := hR z hzR (ht.trans_le hz.2.1)
    refine ⟨hM,?_,hStable,?_⟩
    · apply hInv.trans
      have hzh := hnorm ht hz
      have hx : 1+‖z‖ ≤ (2+|E|+w)*H := by
        nlinarith [mul_le_mul_of_nonneg_left hH (show 0 ≤ 1+|E|+w by positivity)]
      exact (mul_le_mul_of_nonneg_left hx hC.le).trans_eq (by ring)
    · have hc : ‖P.constant z‖ ≤ ‖P.K₀‖+‖z‖*‖distinguished d‖ := by
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul])
      have hz' : ‖z‖ ≤ (|E|+w+1)*H := by
        nlinarith [hnorm ht hz,mul_le_mul_of_nonneg_left hH (show 0 ≤ |E|+w by positivity)]
      have h₀ := mul_le_mul_of_nonneg_left hH (norm_nonneg P.K₀)
      have hj := mul_le_mul_of_nonneg_right hz' (norm_nonneg (distinguished d))
      nlinarith
  · intro t H ht z hz z' hz'
    exact hLip z (hstrip ht hz) z' (hstrip ht hz')

end PolynomialWigner
