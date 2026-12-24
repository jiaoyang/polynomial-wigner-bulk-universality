import PolynomialWigner.ActualCoefficientSquareSums
import PolynomialWigner.HilbertSchmidt
import PolynomialWigner.ZeroEntryEvent

/-! Conversion of physical cut energies to Hilbert--Schmidt and eta scales. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Fixed internal block operator norm is bounded by Hilbert--Schmidt norm,
with only the square root of the internal dimension as a factor. -/
theorem internal_opNorm_le_sqrt_card_HS {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ‖A‖ ≤ Real.sqrt (Fintype.card n) * rectangularHS A := by
  apply matrix_opNorm_le_row_sum A _ (mul_nonneg (Real.sqrt_nonneg _) (rectangularHS_nonneg A))
  intro i
  have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : n => (1 : ℝ)) (fun j => ‖A i j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun l _ => sq_nonneg ‖A j l‖)) (Finset.mem_univ i)

/-- The squared internal norm bound has a dimension factor independent of N. -/
theorem internal_opNorm_sq_le_card_energy {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) : ‖A‖^2 ≤ (Fintype.card n : ℝ)*entryEnergy A := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (internal_opNorm_le_sqrt_card_HS A) 2
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n)),rectangularHS_sq] using hh

/-- Reordering physical and internal entries preserves total Hilbert--Schmidt energy. -/
theorem physicalBlocks_entryEnergy {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix (m × n) (m × n) ℂ) :
    (∑ i, ∑ j, entryEnergy (physicalBlocks T i j)) = entryEnergy T := by
  simp only [entryEnergy,physicalBlocks_apply,Fintype.sum_prod_type]
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, ‖T (a,i) (b,j)‖^2) =
        ∑ i, ∑ a, ∑ j, ∑ b, ‖T (a,i) (b,j)‖^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, ‖T (a,i) (b,j)‖^2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm

/-- The local block energy used in cut estimates is controlled by the full
Hilbert--Schmidt energy with only a fixed internal-dimension constant. -/
theorem physicalBlockEnergy_le_internal_card_HS_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix (m × n) (m × n) ℂ) :
    physicalBlockEnergy (physicalBlocks T) ≤ (Fintype.card m : ℝ)*rectangularHS T^2 := by
  rw [rectangularHS_sq,← physicalBlocks_entryEnergy T]
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    internal_opNorm_sq_le_card_energy (physicalBlocks T i j)))

/-- Inserting the regular energy bound gives the positive-order cut scale
with no remaining power of physical dimension. -/
theorem repeated_cut_energy_scale (N : ℕ) (hN : 0 < N) (η C E Z : ℝ)
    (hη : 0 < η) (hE : 0 ≤ E) (henergy : E ≤ (N : ℝ)*Z/η^2) :
    ((N : ℝ)⁻¹*C)^2*(8*((N : ℝ)+1)*E) ≤ 16*C^2*Z/η^2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    _ ≤ ((N : ℝ)⁻¹*C)^2*(16*(N : ℝ)*E) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith
    _ ≤ ((N : ℝ)⁻¹*C)^2*(16*(N : ℝ)*((N : ℝ)*Z/η^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp; ring

/-- The initial off-diagonal cut retains one inverse power of N in its
square sum, giving the `N⁻¹/²` factor after taking square roots. -/
theorem initial_cut_energy_scale (N : ℕ) (hN : 0 < N) (η C E Z : ℝ)
    (hη : 0 < η) (henergy : E ≤ (N : ℝ)*Z/η^2) :
    4*((N : ℝ)⁻¹*C)^2*E ≤ 4*C^2*Z/((N : ℝ)*η^2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_of_nonneg_left henergy (by positivity : 0 ≤ 4*((N : ℝ)⁻¹*C)^2)).trans_eq
  field_simp
  ring

end PolynomialWigner
