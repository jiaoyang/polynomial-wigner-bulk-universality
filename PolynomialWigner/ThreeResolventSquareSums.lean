import PolynomialWigner.ThreeResolventJets

/-! Physical square sums of the two-observable cut budget. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {n A : Type*} [Fintype n] [NormedAddCommGroup A]

theorem twoSiteBlockNorm_le_four (Y : Matrix n n A) (Q : ℝ)
    (hY : ∀ i j, ‖Y i j‖ ≤ Q) (i j : n) : twoSiteBlockNorm Y i j ≤ 4*Q := by
  dsimp only [twoSiteBlockNorm]
  linarith [hY i i,hY j j,hY i j,hY j i]

/-- The exact local budget permitted by the two-observable grading. -/
def localTripleCutNorm (Y₀ Y₁ Z : Matrix n n A) (i j : n) : ℝ :=
  twoSiteBlockNorm Z i j + twoSiteBlockNorm Y₀ i j*twoSiteBlockNorm Y₁ i j

theorem localTripleCutNorm_nonneg (Y₀ Y₁ Z : Matrix n n A) (i j : n) :
    0 ≤ localTripleCutNorm Y₀ Y₁ Z i j :=
  add_nonneg (twoSiteBlockNorm_nonneg _ _ _)
    (mul_nonneg (twoSiteBlockNorm_nonneg _ _ _) (twoSiteBlockNorm_nonneg _ _ _))

/-- One pair is put in maximum norm and the other in square sum. This is
the regularity allocation in the higher-order trace branch of (3.44). -/
theorem localTripleCutNorm_sq_le (Y₀ Y₁ Z : Matrix n n A) (Q : ℝ) (hQ : 0 ≤ Q)
    (hY₀ : ∀ i j, ‖Y₀ i j‖ ≤ Q) (i j : n) :
    localTripleCutNorm Y₀ Y₁ Z i j ^ 2 ≤
      2*(twoSiteBlockNorm Z i j)^2+32*Q^2*(twoSiteBlockNorm Y₁ i j)^2 := by
  have ha := twoSiteBlockNorm_nonneg Z i j
  have hb := twoSiteBlockNorm_nonneg Y₁ i j
  have hc := twoSiteBlockNorm_nonneg Y₀ i j
  have hh : localTripleCutNorm Y₀ Y₁ Z i j ≤ twoSiteBlockNorm Z i j+4*Q*twoSiteBlockNorm Y₁ i j := by
    exact add_le_add_left (mul_le_mul_of_nonneg_right (twoSiteBlockNorm_le_four Y₀ Q hY₀ i j) hb) _
  apply (pow_le_pow_left₀ (localTripleCutNorm_nonneg _ _ _ _ _) hh 2).trans
  nlinarith [sq_nonneg (twoSiteBlockNorm Z i j-4*Q*twoSiteBlockNorm Y₁ i j)]

/-- Square-summing all higher trace cuts costs only one repeated site. -/
theorem local_triple_cut_square_sum_le (f : n → n → ℂ) (Y₀ Y₁ Z : Matrix n n A)
    (C Q : ℝ) (hQ : 0 ≤ Q) (hY₀ : ∀ i j, ‖Y₀ i j‖ ≤ Q)
    (hf : ∀ i j, ‖f i j‖ ≤ C*localTripleCutNorm Y₀ Y₁ Z i j) :
    (∑ i, ∑ j, ‖f i j‖^2) ≤
      16*C^2*((Fintype.card n : ℝ)+1)*(physicalBlockEnergy Z+16*Q^2*physicalBlockEnergy Y₁) := by
  calc
    _ ≤ ∑ i, ∑ j, C^2*(2*(twoSiteBlockNorm Z i j)^2+32*Q^2*(twoSiteBlockNorm Y₁ i j)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf i j) 2).trans
      simpa only [mul_pow] using mul_le_mul_of_nonneg_left
        (localTripleCutNorm_sq_le Y₀ Y₁ Z Q hQ hY₀ i j) (sq_nonneg C)
    _ = C^2*(2*(∑ i, ∑ j, (twoSiteBlockNorm Z i j)^2)+
        32*Q^2*(∑ i, ∑ j, (twoSiteBlockNorm Y₁ i j)^2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_assoc]
    _ ≤ C^2*(2*(8*((Fintype.card n : ℝ)+1)*physicalBlockEnergy Z)+
        32*Q^2*(8*((Fintype.card n : ℝ)+1)*physicalBlockEnergy Y₁)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (twoSiteBlockNorm_square_sum_le Z) (by norm_num))
        (mul_le_mul_of_nonneg_left (twoSiteBlockNorm_square_sum_le Y₁) (by positivity))) (sq_nonneg C)
    _ = _ := by ring

/-- Diagonal cuts retain the initial inverse square-root dimension gain
at every derivative order. -/
theorem diagonal_triple_cut_square_sum_le (f : n → ℂ) (Y₀ Y₁ Z : Matrix n n A)
    (C Q : ℝ) (hQ : 0 ≤ Q) (hY₀ : ∀ i j, ‖Y₀ i j‖ ≤ Q)
    (hf : ∀ i, ‖f i‖ ≤ C*localTripleCutNorm Y₀ Y₁ Z i i) :
    (∑ i, ‖f i‖^2) ≤ 32*C^2*(physicalBlockEnergy Z+16*Q^2*physicalBlockEnergy Y₁) := by
  calc
    _ ≤ ∑ i, C^2*(32*‖Z i i‖^2+512*Q^2*‖Y₁ i i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2).trans
      have hh := mul_le_mul_of_nonneg_left (localTripleCutNorm_sq_le Y₀ Y₁ Z Q hQ hY₀ i i) (sq_nonneg C)
      apply (by simpa only [mul_pow] using hh : (C*localTripleCutNorm Y₀ Y₁ Z i i)^2 ≤ _).trans_eq
      dsimp only [twoSiteBlockNorm]
      ring
    _ = C^2*(32*(∑ i, ‖Z i i‖^2)+512*Q^2*(∑ i, ‖Y₁ i i‖^2)) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_assoc]
    _ ≤ C^2*(32*physicalBlockEnergy Z+512*Q^2*physicalBlockEnergy Y₁) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (diagonal_block_square_sum_le Z) (by norm_num))
        (mul_le_mul_of_nonneg_left (diagonal_block_square_sum_le Y₁) (by positivity))) (sq_nonneg C)
    _ = _ := by ring

/-- Uniform single-entry trace bounds have exactly the two long-block
scales appearing in the article, independent of derivative order. -/
theorem local_triple_cut_max (f : n → n → ℂ) (Y₀ Y₁ Z : Matrix n n A)
    (C Q T : ℝ) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hY₀ : ∀ i j, ‖Y₀ i j‖ ≤ Q) (hY₁ : ∀ i j, ‖Y₁ i j‖ ≤ Q)
    (hZ : ∀ i j, ‖Z i j‖ ≤ T)
    (hf : ∀ i j, ‖f i j‖ ≤ C*localTripleCutNorm Y₀ Y₁ Z i j) (i j : n) :
    ‖f i j‖ ≤ C*(4*T+16*Q^2) := by
  apply (hf i j).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply (add_le_add (twoSiteBlockNorm_le_four Z T hZ i j)
    (mul_le_mul (twoSiteBlockNorm_le_four Y₀ Q hY₀ i j) (twoSiteBlockNorm_le_four Y₁ Q hY₁ i j)
      (twoSiteBlockNorm_nonneg Y₁ i j) (by positivity))).trans_eq
  ring

end PolynomialWigner
