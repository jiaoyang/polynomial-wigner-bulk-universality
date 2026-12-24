import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A common deterministic constant for the finitely many cut-order budgets.
No physical dimension or spectral parameter enters this construction. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem exists_cut_common_constant {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ s, f i ≤ C ∧ f i ≤ C^2 := by
  let C := 1+∑ i ∈ s, |f i|
  have hsum : 0 ≤ ∑ i ∈ s, |f i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,fun i hi => ?_⟩
  have habs : |f i| ≤ ∑ j ∈ s, |f j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f j)) hi
  have hfi : f i ≤ C := by dsimp [C]; linarith [le_abs_self (f i)]
  exact ⟨hfi,hfi.trans (by nlinarith)⟩

end PolynomialWigner
