import PolynomialWigner.BilinearHighMoments

/-! Exact finite cut averaging for off-diagonal quadratic forms. Averaging
over Boolean partitions decouples the two entry families without an assumption. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Flip one membership bit of a finite partition. -/
def flipPartition (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := fun s j => if j = i then !(s j) else s j
  invFun := fun s j => if j = i then !(s j) else s j
  left_inv s := by funext j; by_cases h : j = i <;> simp [h]
  right_inv s := by funext j; by_cases h : j = i <;> simp [h]

@[simp] theorem flipPartition_self (i : ι) (s : ι → Bool) : flipPartition i s i = !(s i) := by
  simp [flipPartition]

@[simp] theorem flipPartition_other (i j : ι) (h : j ≠ i) (s : ι → Bool) :
    flipPartition i s j = s j := by simp [flipPartition,h]

def partitionPair (s : ι → Bool) (i j : ι) (z : ℂ) : ℂ :=
  if s i = true ∧ s j = false then z else 0

/-- Every ordered pair of distinct labels lies across exactly one of four
patterns of the two membership bits. -/
theorem partitionPair_four (s : ι → Bool) (i j : ι) (hij : i ≠ j) (z : ℂ) :
    partitionPair s i j z + partitionPair (flipPartition i s) i j z +
      partitionPair (flipPartition j s) i j z +
      partitionPair (flipPartition i (flipPartition j s)) i j z = z := by
  simp only [partitionPair,flipPartition_self,flipPartition_other _ _ hij,
    flipPartition_other _ _ (Ne.symm hij)]
  cases s i <;> cases s j <;> simp

/-- Exact pair-counting identity, obtained by bijective bit flips. -/
theorem four_mul_sum_partitionPair (i j : ι) (hij : i ≠ j) (z : ℂ) :
    4 * (∑ s : ι → Bool, partitionPair s i j z) = (Fintype.card (ι → Bool) : ℂ) * z := by
  have hi := (flipPartition i).sum_comp (fun s => partitionPair s i j z)
  have hj := (flipPartition j).sum_comp (fun s => partitionPair s i j z)
  have hij' := (flipPartition j).sum_comp (fun s => partitionPair (flipPartition i s) i j z)
  have hh := congrArg (fun g : (ι → Bool) → ℂ => ∑ s, g s)
    (funext (fun s => partitionPair_four s i j hij z))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [hi,hj,hij',hi] at hh
  linear_combination hh

/-- An off-diagonal quadratic expression with arbitrary complex summands. -/
def offDiagonalSum (T : ι → ι → ℂ) : ℂ := ∑ i, ∑ j, if i = j then 0 else T i j

/-- The part crossing one Boolean partition. -/
def partitionSum (T : ι → ι → ℂ) (s : ι → Bool) : ℂ :=
  ∑ i, ∑ j, partitionPair s i j (T i j)

/-- Four times the sum over cuts is the number of cuts times the full
 off-diagonal expression. This is the exact decoupling identity. -/
theorem four_mul_sum_partitionSum (T : ι → ι → ℂ) :
    4 * (∑ s : ι → Bool, partitionSum T s) =
      (Fintype.card (ι → Bool) : ℂ) * offDiagonalSum T := by
  simp only [partitionSum,offDiagonalSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  by_cases hij : i = j
  · subst j
    simp [partitionPair]
  · simpa only [if_neg hij] using four_mul_sum_partitionPair i j hij (T i j)

/-- The full off-diagonal form is four times the average of its decoupled cuts. -/
theorem offDiagonalSum_eq_partition_average (T : ι → ι → ℂ) :
    offDiagonalSum T = 4 * ∑ s : ι → Bool,
      ((Fintype.card (ι → Bool) : ℂ)⁻¹) * partitionSum T s := by
  have hn : (Fintype.card (ι → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ι → Bool) ≠ 0)
  rw [← Finset.mul_sum]
  have h := four_mul_sum_partitionSum T
  calc
    _ = (Fintype.card (ι → Bool) : ℂ)⁻¹ *
        ((Fintype.card (ι → Bool) : ℂ) * offDiagonalSum T) := by
      rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    _ = (Fintype.card (ι → Bool) : ℂ)⁻¹ * (4 * ∑ s, partitionSum T s) := by rw [h]
    _ = _ := by ring

/-- Jensen turns the exact cut average into a dimension-free moment bound. -/
theorem norm_offDiagonalSum_pow_le_partition_average (T : ι → ι → ℂ) (n : ℕ) :
    ‖offDiagonalSum T‖ ^ n ≤
      4 ^ n * ∑ s : ι → Bool, (Fintype.card (ι → Bool) : ℝ)⁻¹ * ‖partitionSum T s‖ ^ n := by
  let c : ℝ := (Fintype.card (ι → Bool) : ℝ)⁻¹
  have hcard : 0 < (Fintype.card (ι → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 ≤ c := inv_nonneg.mpr hcard.le
  have hsum : (∑ _s : ι → Bool, c) = 1 := by simp [c,hcard.ne']
  have hnorm : ‖offDiagonalSum T‖ ≤ 4 * ∑ s : ι → Bool, c * ‖partitionSum T s‖ := by
    rw [offDiagonalSum_eq_partition_average,norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ s : ι → Bool, ‖((Fintype.card (ι → Bool) : ℂ)⁻¹) * partitionSum T s‖ := norm_sum_le _ _
      _ = _ := by simp [norm_mul,norm_inv,Complex.norm_natCast,c]
  have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _s : ι → Bool => c) (fun s => ‖partitionSum T s‖) (fun _ _ => hc) hsum
    (fun _ _ => norm_nonneg _) n
  calc
    _ ≤ (4 * ∑ s : ι → Bool, c * ‖partitionSum T s‖) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm n
    _ = 4 ^ n * (∑ s : ι → Bool, c * ‖partitionSum T s‖) ^ n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)

end PolynomialWigner
