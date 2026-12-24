import PolynomialWigner.ActualPolynomialChannels
import PolynomialWigner.ActualHigherTraceSquareSums

/-! Cut square sums over the complete independent-entry coordinate family. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- An upper triangular sum of nonnegative numbers is bounded by the full
physical matrix sum. -/
theorem sum_upper_triangular_le {N : ℕ} (B : Fin N → Fin N → ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    (∑ a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, B a.1.1 a.1.2) ≤ ∑ i, ∑ j, B i j := by
  rw [←Finset.sum_subtype (Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≤ p.2))
    (by simp) (fun p : Fin N × Fin N => B p.1 p.2),Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · exact le_rfl
  · exact hB i j

/-- Reindexing the actual independent coordinates incurs only the fixed
number of Wigner matrices and the two real coordinates. -/
theorem entry_coordinate_square_sum_le {k N : ℕ} (F : EntryIndex k N × Bool → ℂ)
    (B : Fin N → Fin N → ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hF : ∀ v, ‖F v‖^2 ≤ B v.1.2.1.1 v.1.2.1.2) :
    (∑ v, ‖F v‖^2) ≤ (2*(k : ℝ))*(∑ i, ∑ j, B i j) := by
  calc
    _ ≤ ∑ v : EntryIndex k N × Bool, B v.1.2.1.1 v.1.2.1.2 := Finset.sum_le_sum (fun v _ => hF v)
    _ = (2*(k : ℝ))*(∑ a : {ij : Fin N × Fin N // ij.1 ≤ ij.2}, B a.1.1 a.1.2) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_bool,
        Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_upper_triangular_le B hB) (by positivity)

/-- Initial cuts retain the full Hilbert--Schmidt gain on the entire actual
entry family, including the diagonal coordinates. -/
theorem entry_coordinate_initial_square_sum {k N : ℕ} {A : Type*} [NormedAddCommGroup A]
    (F : EntryIndex k N × Bool → ℂ) (Y : Matrix (Fin N) (Fin N) A) (C : ℝ)
    (hF : ∀ v, ‖F v‖ ≤ C*(‖Y v.1.2.1.1 v.1.2.1.2‖+‖Y v.1.2.1.2 v.1.2.1.1‖)) :
    (∑ v, ‖F v‖^2) ≤ 8*(k : ℝ)*C^2*physicalBlockEnergy Y := by
  have hb : (∑ v, ‖F v‖^2) ≤ (2*(k : ℝ))*(∑ i, ∑ j, 2*C^2*(‖Y i j‖^2+‖Y j i‖^2)) := by
    apply entry_coordinate_square_sum_le F _ (by intros; positivity)
    intro v
    apply (pow_le_pow_left₀ (norm_nonneg _) (hF v) 2).trans
    have hh : (‖Y v.1.2.1.1 v.1.2.1.2‖+‖Y v.1.2.1.2 v.1.2.1.1‖)^2 ≤
        2*(‖Y v.1.2.1.1 v.1.2.1.2‖^2+‖Y v.1.2.1.2 v.1.2.1.1‖^2) := by
      nlinarith [sq_nonneg (‖Y v.1.2.1.1 v.1.2.1.2‖-‖Y v.1.2.1.2 v.1.2.1.1‖)]
    simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hh (sq_nonneg C)
  apply hb.trans_eq
  simp only [Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ‖Y j i‖^2)]
  change 2*(k : ℝ)*(2*C^2*(physicalBlockEnergy Y+physicalBlockEnergy Y)) = _
  ring

/-- Repeated-site coefficient cuts lose one physical dimension, exactly as
in the positive-order branch of (3.44). -/
theorem entry_coordinate_local_square_sum {k N : ℕ} {A : Type*} [NormedAddCommGroup A]
    (F : EntryIndex k N × Bool → ℂ) (Y : Matrix (Fin N) (Fin N) A) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ v, ‖F v‖ ≤ C*twoSiteBlockNorm Y v.1.2.1.1 v.1.2.1.2) :
    (∑ v, ‖F v‖^2) ≤ 16*(k : ℝ)*C^2*((N : ℝ)+1)*physicalBlockEnergy Y := by
  have hb := entry_coordinate_square_sum_le F (fun i j => C^2*twoSiteBlockNorm Y i j^2)
    (by intros; positivity) (fun v => by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hF v) 2)
  have he (i j : Fin N) : ‖(twoSiteBlockNorm Y i j : ℂ)‖ = twoSiteBlockNorm Y i j := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (twoSiteBlockNorm_nonneg Y i j)]
  have hsum := local_cut_square_sum_le (fun i j => (twoSiteBlockNorm Y i j : ℂ)) Y 1 (by norm_num)
    (by intro i j; rw [he,one_mul])
  simp only [he,one_pow,one_mul,Fintype.card_fin] at hsum
  apply hb.trans
  simp only [←Finset.mul_sum]
  calc
    _ ≤ (2*(k : ℝ))*(C^2*(8*((N : ℝ)+1)*physicalBlockEnergy Y)) := by gcongr
    _ = _ := by ring

/-- The same complete-coordinate reindexing applies to the genuine two
cyclic branches of every positive scalar-trace derivative. -/
theorem entry_coordinate_triple_square_sum {k N : ℕ} {A : Type*} [NormedAddCommGroup A]
    (F : EntryIndex k N × Bool → ℂ) (Y₀ Y₁ Z : Bool → Matrix (Fin N) (Fin N) A)
    (C Q : ℝ) (hQ : 0 ≤ Q) (hY₀ : ∀ v i j, ‖Y₀ v i j‖ ≤ Q)
    (hF : ∀ v, ‖F v‖ ≤ C*(localTripleCutNorm (Y₀ false) (Y₁ false) (Z false) v.1.2.1.1 v.1.2.1.2+
      localTripleCutNorm (Y₀ true) (Y₁ true) (Z true) v.1.2.1.1 v.1.2.1.2)) :
    (∑ v, ‖F v‖^2) ≤ 64*(k : ℝ)*C^2*((N : ℝ)+1)*
      (physicalBlockEnergy (Z false)+physicalBlockEnergy (Z true)+
        16*Q^2*(physicalBlockEnergy (Y₁ false)+physicalBlockEnergy (Y₁ true))) := by
  let B := fun i j => localTripleCutNorm (Y₀ false) (Y₁ false) (Z false) i j+
    localTripleCutNorm (Y₀ true) (Y₁ true) (Z true) i j
  have hB : ∀ i j, 0 ≤ B i j := fun i j => add_nonneg
    (localTripleCutNorm_nonneg _ _ _ _ _) (localTripleCutNorm_nonneg _ _ _ _ _)
  have he (i j : Fin N) : ‖(B i j : ℂ)‖ = B i j := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hB i j)]
  have hs := two_branch_triple_square_sum (fun i j => (B i j : ℂ)) Y₀ Y₁ Z 1 Q hQ hY₀
    (by intro i j; rw [he,one_mul])
  simp only [he,one_pow,mul_one,Fintype.card_fin] at hs
  apply (entry_coordinate_square_sum_le F (fun i j => C^2*B i j^2) (by intros; positivity)
    (fun v => by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hF v) 2)).trans
  simp only [←Finset.mul_sum]
  calc
    _ ≤ (2*(k : ℝ))*(C^2*(32*((N : ℝ)+1)*
      (physicalBlockEnergy (Z false)+physicalBlockEnergy (Z true)+
        16*Q^2*(physicalBlockEnergy (Y₁ false)+physicalBlockEnergy (Y₁ true))))) := by gcongr
    _ = _ := by ring

end PolynomialWigner
