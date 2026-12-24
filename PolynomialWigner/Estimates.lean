import Mathlib.Data.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Deterministic estimates in Sections 3 and 4

These results prove the positivity step in Lemma 4.1, and the scalar
absorption used in the last step of the high-moment argument.  They do not
assume, or claim to prove, the two-resolvent estimate itself.
-/

namespace PolynomialWigner

open scoped BigOperators

/-- A single nonnegative summand in (4.5), including its normalization by `N`.
The real variables `x` and `y` are the centered eigenvalues. -/
noncomputable def overlapSummand (N η x y : ℝ) (a : ℂ) : ℝ :=
  η ^ 2 * ‖a‖ ^ 2 / (N * (x ^ 2 + η ^ 2) * (y ^ 2 + η ^ 2))

theorem overlapSummand_nonneg {N η : ℝ} (hN : 0 < N) (hη : 0 < η)
    (x y : ℝ) (a : ℂ) : 0 ≤ overlapSummand N η x y a := by
  unfold overlapSummand
  positivity

/-- A summand of a nonnegative finite sum is bounded by a bound for the sum.
This is the reason no union bound over random eigenvector labels is needed. -/
theorem summand_le_total_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (C : ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsum : ∑ i, f i ≤ C) (i : ι) : f i ≤ C := by
  classical
  exact (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)).trans hsum

/-- The numerical implication of (4.5) used in (4.6).

If both centered eigenvalues lie in `[-η, η]` and the positive spectral sum
is at most `C`, every overlap amplitude has square at most `4 * N * η² * C`.
The eigenvalue labels need not be distinct and no simple-spectrum hypothesis
is used.
-/
theorem overlap_sq_le_of_positive_sum {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (a : ι → ι → ℂ) {N η C : ℝ}
    (hN : 0 < N) (hη : 0 < η)
    (hsum : (∑ p : ι × ι, overlapSummand N η (x p.1) (x p.2)
      (a p.1 p.2)) ≤ C)
    (i j : ι) (hi : |x i| ≤ η) (hj : |x j| ≤ η) :
    ‖a i j‖ ^ 2 ≤ 4 * N * η ^ 2 * C := by
  classical
  have hnonneg : ∀ p : ι × ι,
      0 ≤ overlapSummand N η (x p.1) (x p.2) (a p.1 p.2) :=
    fun p => overlapSummand_nonneg hN hη _ _ _
  have hC : 0 ≤ C :=
    (Finset.sum_nonneg (fun p _ => hnonneg p)).trans hsum
  have hterm := summand_le_total_bound
    (fun p : ι × ι => overlapSummand N η (x p.1) (x p.2) (a p.1 p.2))
    C hnonneg hsum (i, j)
  have hi_prod : 0 ≤ (η - x i) * (η + x i) :=
    mul_nonneg (sub_nonneg.mpr (abs_le.mp hi).2)
      (by linarith [(abs_le.mp hi).1])
  have hj_prod : 0 ≤ (η - x j) * (η + x j) :=
    mul_nonneg (sub_nonneg.mpr (abs_le.mp hj).2)
      (by linarith [(abs_le.mp hj).1])
  have hi_sq : x i ^ 2 + η ^ 2 ≤ 2 * η ^ 2 := by nlinarith
  have hj_sq : x j ^ 2 + η ^ 2 ≤ 2 * η ^ 2 := by nlinarith
  have hden : 0 < N * (x i ^ 2 + η ^ 2) * (x j ^ 2 + η ^ 2) := by
    positivity
  have hweighted : η ^ 2 * ‖a i j‖ ^ 2 ≤
      C * (N * (x i ^ 2 + η ^ 2) * (x j ^ 2 + η ^ 2)) := by
    exact (div_le_iff₀ hden).mp hterm
  have hbound : η ^ 2 * ‖a i j‖ ^ 2 ≤ η ^ 2 * (4 * N * η ^ 2 * C) := by
    calc
      η ^ 2 * ‖a i j‖ ^ 2 ≤
          C * (N * (x i ^ 2 + η ^ 2) * (x j ^ 2 + η ^ 2)) := hweighted
      _ ≤ C * (N * (2 * η ^ 2) * (2 * η ^ 2)) := by
        gcongr
      _ = η ^ 2 * (4 * N * η ^ 2 * C) := by ring
  exact (mul_le_mul_left (sq_pos_of_pos hη)).mp hbound

/-- Elementary Young absorption for the last inequality in (3.61).
Here `x` can be the positive `2q`-moment root. -/
theorem sqrt_absorption {x A B : ℝ} (hx : 0 ≤ x)
    (h : x ≤ A + B * Real.sqrt x) : x ≤ 2 * A + B ^ 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - B)]

/-- A version with a remaining coefficient of at most one half, as in
the first absorption step following (3.60). -/
theorem half_linear_sqrt_absorption {x A B : ℝ} (hx : 0 ≤ x)
    (h : x ≤ x / 2 + A + B * Real.sqrt x) :
    x ≤ 4 * A + 4 * B ^ 2 := by
  nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x / 2 - B)]

end PolynomialWigner
