import PolynomialWigner.IndependentComplexMoments
import Mathlib.Data.Fin.Tuple.Basic

/-! Independence and exact second moments of the actual off-diagonal Wigner
row. Lower-triangular entries are conjugates of distinct upper-triangular
variables; no scalar-coordinate independence is assumed. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

/-- The independent upper-triangular variable underlying a row entry. -/
def rowEntryIndex {k N : ℕ} (i : Fin (N+1)) (a : Fin k × Fin N) :
    EntryIndex k (N+1) :=
  (a.1, ⟨(min i (i.succAbove a.2), max i (i.succAbove a.2)), min_le_max⟩)

theorem rowEntryIndex_injective {k N : ℕ} (i : Fin (N+1)) :
    Function.Injective (rowEntryIndex (k := k) i) := by
  intro a b h
  have hr : a.1 = b.1 := congrArg (fun c : EntryIndex k (N+1) => c.1) h
  have hmin : min i (i.succAbove a.2) = min i (i.succAbove b.2) :=
    congrArg (fun c : EntryIndex k (N+1) => c.2.1.1) h
  have hmax : max i (i.succAbove a.2) = max i (i.succAbove b.2) :=
    congrArg (fun c : EntryIndex k (N+1) => c.2.1.2) h
  have hj : i.succAbove a.2 = i.succAbove b.2 := by
    rcases le_total i (i.succAbove a.2) with ha | ha <;>
      rcases le_total i (i.succAbove b.2) with hb | hb
    · simpa only [max_eq_right ha, max_eq_right hb] using hmax
    · have h1 : i = i.succAbove b.2 := by
        simpa only [min_eq_left ha, min_eq_right hb] using hmin
      have h2 : i.succAbove a.2 = i := by
        simpa only [max_eq_right ha, max_eq_left hb] using hmax
      exact h2.trans h1
    · have h1 : i.succAbove a.2 = i := by
        simpa only [min_eq_right ha, min_eq_left hb] using hmin
      have h2 : i = i.succAbove b.2 := by
        simpa only [max_eq_left ha, max_eq_right hb] using hmax
      exact h1.trans h2
    · simpa only [min_eq_right ha, min_eq_right hb] using hmin
  exact Prod.ext hr (Fin.succAbove_right_injective hj)

namespace WignerInput
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The actual off-diagonal row, with both the input-matrix and column labels. -/
def offDiagonalRow (i : Fin (N+1)) (a : Fin k × Fin N) (ω : Ω) : ℂ :=
  W.X (N+1) a.1 ω i (i.succAbove a.2)

omit [IsProbabilityMeasure μ] in
theorem entry_eq_star_transpose (n : ℕ) (r : Fin k) (ω : Ω) (i j : Fin n) :
    W.X n r ω i j = star (W.X n r ω j i) := by
  exact (congrArg (fun T : Matrix (Fin n) (Fin n) ℂ => T i j) (W.hermitian n r ω)).symm

/-- An actual row is independent, even when it crosses the matrix diagonal. -/
theorem independent_offDiagonalRow (i : Fin (N+1)) :
    iIndepFun (W.offDiagonalRow i) μ := by
  let g : (Fin k × Fin N) → ℂ → ℂ :=
    fun a z => if i ≤ i.succAbove a.2 then z else star z
  have hg (a : Fin k × Fin N) : Measurable (g a) := by
    dsimp [g]
    split_ifs
    · exact measurable_id
    · exact continuous_star.measurable
  have hi := (W.independent_entries (N+1)).precomp (rowEntryIndex_injective i)
  have hc := hi.comp g hg
  convert hc using 1
  funext a ω
  dsimp only [offDiagonalRow, Function.comp_def, g, rowEntryIndex]
  split_ifs with h
  · simp [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    exact W.entry_eq_star_transpose _ _ _ _ _

/-- Both halves of the row have the same normalized variance. -/
theorem offDiagonalRow_variance (i : Fin (N+1)) (a : Fin k × Fin N) :
    (∫ ω, ‖W.offDiagonalRow i a ω‖ ^ 2 ∂μ) = ((N+1 : ℕ) : ℝ)⁻¹ := by
  by_cases h : i < i.succAbove a.2
  · exact W.variance (N+1) (Nat.succ_pos _) _ _ _ h
  · have h' : i.succAbove a.2 < i :=
      lt_of_le_of_ne (le_of_not_gt h) (Fin.succAbove_ne i a.2)
    have he (ω : Ω) : ‖W.offDiagonalRow i a ω‖ = ‖W.X (N+1) a.1 ω (i.succAbove a.2) i‖ := by
      rw [offDiagonalRow, W.entry_eq_star_transpose, norm_star]
    simp_rw [he]
    exact W.variance (N+1) (Nat.succ_pos _) _ _ _ h'

/-- Exact quadratic-form expectation for the original independent row. -/
theorem offDiagonalRow_quadratic_mean (i : Fin (N+1))
    (A : Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ) :
    (∫ ω, ∑ a, ∑ b, A a b *
      (W.offDiagonalRow i a ω * star (W.offDiagonalRow i b ω)) ∂μ) =
        (((N+1 : ℕ) : ℂ)⁻¹) * Matrix.trace A := by
  rw [integral_independent_quadratic_form (W.offDiagonalRow i)
    (fun a => W.measurable_entry _ _ _ _)
    (fun a => W.moment_integrable _ _ _ _ 2) (W.independent_offDiagonalRow i)
    (fun a => W.centered _ _ _ _)]
  simp_rw [W.offDiagonalRow_variance]
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

/-- The corresponding exact row-linear variance, with no unspecified constant. -/
theorem offDiagonalRow_linear_variance (i : Fin (N+1)) (a : Fin k × Fin N → ℂ) :
    (∫ ω, ‖∑ b, a b * W.offDiagonalRow i b ω‖ ^ 2 ∂μ) =
      (((N+1 : ℕ) : ℝ)⁻¹) * ∑ b, ‖a b‖ ^ 2 := by
  rw [integral_sq_norm_independent_sum (W.offDiagonalRow i)
    (fun b => W.measurable_entry _ _ _ _)
    (fun b => W.moment_integrable _ _ _ _ 2) (W.independent_offDiagonalRow i)
    (fun b => W.centered _ _ _ _)]
  simp_rw [W.offDiagonalRow_variance]
  simp [Finset.mul_sum, mul_comm]

end WignerInput
end PolynomialWigner
