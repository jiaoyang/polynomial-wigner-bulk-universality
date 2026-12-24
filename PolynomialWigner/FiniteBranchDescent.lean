import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! Finite-height bootstrap descent, including the improvement at every mesh point. -/
namespace PolynomialWigner

/-- A small initial branch, a one-step continuity bound, and a strict branch
improvement propagate through every point of a finite descending mesh. -/
theorem finite_branch_descent {n : ℕ} (f : Fin (n+1) → ℝ)
    (r b τ : ℝ) (hinit : f 0 ≤ r)
    (hstep : ∀ j : Fin n, f j.succ ≤ f j.castSucc + τ)
    (himprove : ∀ j, f j ≤ r → f j ≤ b) (hgap : b+τ≤r) :
    ∀ j, f j ≤ b := by
  intro j
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact himprove 0 hinit
  | succ j ih =>
      have hjn : j<n := by omega
      have hprev := ih (by omega)
      apply himprove ⟨j+1,hj⟩
      exact (hstep ⟨j,hjn⟩).trans (add_le_add_right hprev τ) |>.trans hgap

/-- The same argument allows the improved bound and continuity loss to vary
with the height index. -/
theorem finite_branch_descent_varying {n : ℕ} (f b : Fin (n+1) → ℝ)
    (r : ℝ) (τ : Fin n → ℝ) (hinit : f 0 ≤ r)
    (hstep : ∀ j : Fin n, f j.succ ≤ f j.castSucc + τ j)
    (himprove : ∀ j, f j ≤ r → f j ≤ b j)
    (hgap : ∀ j : Fin n,b j.castSucc+τ j≤r) :
    ∀ j, f j ≤ b j := by
  intro j
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact himprove 0 hinit
  | succ j ih =>
      have hjn : j<n := by omega
      have hprev := ih (by omega)
      apply himprove ⟨j+1,hj⟩
      exact ((hstep ⟨j,hjn⟩).trans (add_le_add_right hprev (τ ⟨j,hjn⟩))).trans (hgap ⟨j,hjn⟩)

/-- Collective branch improvement for every row and matrix entry. The index
type may itself depend on the matrix dimension. -/
theorem finite_family_branch_descent {ι : Type*} {n : ℕ}
    (f : Fin (n+1) → ι → ℝ) (r b τ : ℝ)
    (hinit : ∀ a,f 0 a≤r)
    (hstep : ∀ j : Fin n,∀ a,f j.succ a≤f j.castSucc a+τ)
    (himprove : ∀ j,(∀ a,f j a≤r)→∀ a,f j a≤b)
    (hgap : b+τ≤r) : ∀ j a,f j a≤b := by
  intro j
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact himprove 0 hinit
  | succ j ih =>
      have hjn : j<n := by omega
      have hprev := ih (by omega)
      apply himprove ⟨j+1,hj⟩
      intro a
      exact ((hstep ⟨j,hjn⟩ a).trans (add_le_add_right (hprev a) τ)).trans hgap

end PolynomialWigner
