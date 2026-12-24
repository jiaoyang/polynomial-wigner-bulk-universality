import PolynomialWigner_Paper.MixedBounds

/-! Independent heights and both orientations of the mixed problem. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Matrix
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1200000
variable {k d : ℕ} {P : Pencil k d} {D : DysonData P} {z w : ℂ} {E r h C L : ℝ}

structure InBand (E r h : ℝ) (z w : ℂ) : Prop where
  re : z.re = w.re
  interval : |z.re-E| ≤ r
  left : z.im ≠ 0
  right : w.im ≠ 0
  small₁ : |z.im| ≤ h
  small₂ : |w.im| ≤ h

theorem InBand.swap (a : InBand E r h z w) : InBand E r h w z :=
  ⟨a.re.symm, by rw [← a.re]; exact a.interval,a.right,a.left,a.small₂,a.small₁⟩

def side (M : InternalMatrix d) (z : ℂ) := if 0 < z.im then M else Mᴴ

theorem reflectUpper (D : DysonData P) (z : ℂ) (hz : z.im ≠ 0) :
    D.M z = side (D.M (upper z.re |z.im|)) z := by
  rcases lt_or_gt_of_ne hz with h | h
  · have he : upper z.re |z.im| = star z := by
      apply Complex.ext <;> simp [Complex.star_def,upper,abs_of_neg h]
    rw [side,if_neg (not_lt_of_ge h.le),he,D.reflection,Matrix.conjTranspose_conjTranspose]
  · have he : upper z.re |z.im| = z := by apply Complex.ext <;> simp [Complex.star_def,upper,abs_of_pos h]
    rw [side,if_pos h,he]

theorem signedBounds (H : UniformControl D E r h C L) (a : InBand E r h z w) :
    ‖D.M z‖ ≤ C ∧
      ‖D.M z - side (dysonBoundaryValue D z.re) z‖ ≤ C^3 * |z.im| := by
  have hn := H.upperNorm z.re a.interval _ (abs_pos.mpr a.left)
  have hv := H.vertical z.re a.interval _ (abs_pos.mpr a.left)
  rw [reflectUpper D z a.left]
  unfold side
  split
  · exact ⟨hn,hv⟩
  · rw [← Matrix.conjTranspose_sub, Matrix.norm_conjTranspose, Matrix.norm_conjTranspose]
    exact ⟨hn,hv⟩

theorem mixedDistance (a : InBand E r h z w) (hs : ¬ 0 < z.im * w.im) :
    z ≠ w ∧ ‖z-w‖ = |z.im| + |w.im| := by
  have hh : |z.im - w.im| = |z.im| + |w.im| := by
    rcases lt_or_gt_of_ne a.left with hz | hz <;> rcases lt_or_gt_of_ne a.right with hw | hw
    · exact (hs (mul_pos_of_neg_of_neg hz hw)).elim
    · rw [abs_of_neg (sub_neg.mpr (hz.trans hw)),abs_of_pos hw,abs_of_neg hz]; ring
    · rw [abs_of_pos (sub_pos.mpr (hw.trans hz)),abs_of_pos hz,abs_of_neg hw]; ring
    · exact (hs (mul_pos hz hw)).elim
  constructor
  · rintro rfl
    exact hs (mul_self_pos.mpr a.left)
  · apply le_antisymm
    · simpa [Complex.sub_re,Complex.sub_im,a.re,hh] using Complex.norm_le_abs_re_add_abs_im (z-w)
    · simpa [Complex.sub_im,hh] using Complex.abs_im_le_norm (z-w)

theorem signedControl (H : UniformControl D E r h C L) (a : InBand E r h z w) :
    Control P (D.M z) (D.M w) (if 0 < z.im*w.im then 0 else 1) L := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.pairs _ a.interval _ _ (abs_pos.mpr a.left)
    a.small₁ (abs_pos.mpr a.right) a.small₂
  rw [reflectUpper D z a.left,reflectUpper D w a.right]
  unfold side
  have hw : upper w.re |w.im| = upper z.re |w.im| := by rw [a.re]
  rw [hw]
  rcases lt_or_gt_of_ne a.left with hz | hz <;> rcases lt_or_gt_of_ne a.right with hx | hx
  · rw [if_neg (not_lt_of_ge hz.le),if_neg (not_lt_of_ge hx.le),if_pos (mul_pos_of_neg_of_neg hz hx)]
    exact h₂
  · rw [if_neg (not_lt_of_ge hz.le),if_pos hx,if_neg (not_lt_of_ge (mul_neg_of_neg_of_pos hz hx).le)]
    exact h₄
  · rw [if_pos hz,if_neg (not_lt_of_ge hx.le),if_neg (not_lt_of_ge (mul_neg_of_pos_of_neg hz hx).le)]
    exact h₃
  · rw [if_pos hz,if_pos hx,if_pos (mul_pos hz hx)]
    exact h₁

theorem jumpCancellation (M A : InternalMatrix d) (z w : ℂ)
    (ha : trace (hermitianImag M * A) = 0) :
    trace (A * (side M z - side M w)) = 0 := by
  have he : M - Mᴴ = (2 * Complex.I) • hermitianImag M := by
    rw [hermitianImag,smul_inv_smul₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  have hf : trace (A * (M - Mᴴ)) = 0 := by
    rw [he,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_comm,ha,smul_zero]
  unfold side
  split_ifs
  · simp
  · exact hf
  · rw [← neg_sub M Mᴴ, Matrix.mul_neg, Matrix.trace_neg,hf,neg_zero]
  · simp

theorem signedRegular (H : UniformControl D E r h C L) (a : InBand E r h z w)
    (ha : DifferentiableAt ℂ D.M w) (A T : InternalMatrix d)
    (hA : trace (hermitianImag (dysonBoundaryValue D z.re) * A) = 0)
    (hs : IsSolution D z w A T) :
    ‖T‖ ≤ regularConstant d C L * ‖A‖ := by
  obtain ⟨hm,hz⟩ := signedBounds H a
  obtain ⟨hn,hw⟩ := signedBounds H a.swap
  apply regularSolution H.bound H.stability a.left a.right ha hm hn A T hs _ (signedControl H a)
  split
  · rw [zero_mul,norm_zero]
    have hc := H.bound
    positivity
  · rename_i hx
    rw [one_mul]
    obtain ⟨hne,hd⟩ := mixedDistance a hx
    rw [← a.re] at hw
    exact regularTrace A _ _ hne (jumpCancellation _ A z w hA) hz hw hd

theorem signedInverse (H : UniformControl D E r h C L) (a : InBand E r h z w)
    (ha : DifferentiableAt ℂ D.M w) :
    StableWithBound (P.stability (D.M z) (D.M w))
      (if 0 < z.im*w.im then L else mixedConstant P C L / (|z.im| + |w.im|)) := by
  have hc := signedControl H a
  apply stableWithBound_of_lower_bound (P.stabilityLM _ _)
  intro T
  split
  · rename_i hs
    rw [if_pos hs] at hc
    simpa only [zero_mul,norm_zero,add_zero] using hc T
  · rename_i hs
    rw [if_neg hs] at hc
    obtain ⟨hne,hd⟩ := mixedDistance a hs
    rw [← hd]
    exact mixedLower a.left a.right ha (signedBounds H a).1 (signedBounds H a.swap).1
      hne (by rw [hd]; linarith [a.small₁,a.small₂,H.small]) H.stability hc T

#print axioms signedInverse
#print axioms signedRegular
end PolynomialWigner.Paper45
