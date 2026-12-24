import PolynomialWigner.Cumulant
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp

/-!
# Scalar cumulant integration by parts for polynomials

The index `n` in `scalarCumulant m n` denotes a cumulant of order `n+1`.
This convention matches the derivative order in the cumulant expansion.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- The scalar moment--cumulant recursion, grouped by the size of the block
containing the distinguished factor. -/
def scalarCumulant (m : ℕ → ℂ) (n : ℕ) : ℂ :=
  m (n + 1) - ∑ k ∈ Finset.range n,
    if _hk : k < n then (n.choose k : ℂ) * scalarCumulant m k * m (n - k) else 0
termination_by n
decreasing_by exact _hk

theorem scalarCumulant_rec (m : ℕ → ℂ) (n : ℕ) :
    scalarCumulant m n = m (n + 1) - ∑ k ∈ Finset.range n,
      (n.choose k : ℂ) * scalarCumulant m k * m (n - k) := by
  rw [scalarCumulant]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]

@[simp] theorem scalarCumulant_zero (m : ℕ → ℂ) : scalarCumulant m 0 = m 1 := by
  rw [scalarCumulant]
  simp

/-- Exact moment expansion, including all orders up to the monomial degree. -/
theorem scalarCumulant_moment (m : ℕ → ℂ) (hm : m 0 = 1) (n : ℕ) :
    m (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * scalarCumulant m k * m (n - k) := by
  rw [Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hm, mul_one]
  rw [scalarCumulant_rec]
  ring

/-- Terms above the degree are zero, so the polynomial expansion can always
be padded to a common truncation order. -/
theorem scalarCumulant_moment_of_le (m : ℕ → ℂ) (hm : m 0 = 1) {n L : ℕ} (hn : n ≤ L) :
    m (n + 1) = ∑ k ∈ Finset.range (L + 1),
      (n.choose k : ℂ) * scalarCumulant m k * m (n - k) := by
  rw [scalarCumulant_moment m hm n]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro k hk hkn
  have hnk : n < k := by simpa using hkn
  simp [Nat.choose_eq_zero_of_lt hnk]

/-- A polynomial and its formal differentiated jets, with explicit
coefficients. These are the actual derivatives of the polynomial. -/
def cumulantPolynomial (c : ℕ → ℂ) (L : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (L + 1), Polynomial.C (c n) * Polynomial.X ^ n

/-- Formula for the actual iterated formal derivative of the test polynomial. -/
theorem cumulantPolynomial_derivative_eval (c : ℕ → ℂ) (L k : ℕ) (z : ℂ) :
    (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval z =
      ∑ n ∈ Finset.range (L + 1), c n * (n.descFactorial k : ℂ) * z ^ (n - k) := by
  simp only [cumulantPolynomial, Polynomial.iterate_derivative_sum,
    Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_natCast_mul,
    Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The combinatorial factorial normalization in the scalar expansion. -/
theorem descFactorial_div_factorial (n k : ℕ) :
    (n.descFactorial k : ℂ) / (k.factorial : ℂ) = (n.choose k : ℂ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

section RandomVariable
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (h : Ω → ℂ)

def scalarMoment (n : ℕ) : ℂ := ∫ ω, h ω ^ n ∂μ

@[simp] theorem scalarMoment_zero : scalarMoment μ h 0 = 1 := by simp [scalarMoment]


omit [IsProbabilityMeasure μ] in
/-- Integrability of a finite polynomial from the corresponding power moments. -/
theorem cumulantPolynomial_integrable (c : ℕ → ℂ) (L k : ℕ)
    (hi : ∀ n, n ≤ L → Integrable (fun ω => h ω ^ n) μ) :
    Integrable (fun ω => (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω)) μ := by
  simp_rw [cumulantPolynomial_derivative_eval]
  apply integrable_finset_sum
  intro n hn
  exact (hi (n - k) (by have := Finset.mem_range.mp hn; omega)).const_mul _

omit [IsProbabilityMeasure μ] in
/-- The polynomial multiplied by the distinguished entry is integrable using
one further power moment. -/
theorem cumulantPolynomial_weighted_integrable (c : ℕ → ℂ) (L : ℕ)
    (hi : ∀ n, n ≤ L + 1 → Integrable (fun ω => h ω ^ n) μ) :
    Integrable (fun ω => h ω * (cumulantPolynomial c L).eval (h ω)) μ := by
  have hp : ∀ z : ℂ, (cumulantPolynomial c L).eval z =
      ∑ n ∈ Finset.range (L + 1), c n * z ^ n := by
    intro z
    simp only [cumulantPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [hp, Finset.mul_sum]
  simp_rw [show ∀ n ω, h ω * (c n * h ω ^ n) = c n * h ω ^ (n + 1) by
    intros; rw [pow_succ]; ring]
  apply integrable_finset_sum
  intro n hn
  exact (hi (n + 1) (by have := Finset.mem_range.mp hn; omega)).const_mul _

/-- Actual integration-by-parts expansion for every polynomial of degree at
most `L`, written with its iterated derivatives. No cumulant or expansion
identity is assumed. -/
theorem scalarCumulant_polynomial (c : ℕ → ℂ) (L : ℕ)
    (hi : ∀ n, n ≤ L + 1 → Integrable (fun ω => h ω ^ n) μ) :
    (∫ ω, h ω * (cumulantPolynomial c L).eval (h ω) ∂μ) =
      ∑ k ∈ Finset.range (L + 1),
        scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) *
          (∫ ω, (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ) := by
  have hp : ∀ z : ℂ, (cumulantPolynomial c L).eval z =
      ∑ n ∈ Finset.range (L + 1), c n * z ^ n := by
    intro z
    simp only [cumulantPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [hp, Finset.mul_sum]
  simp_rw [show ∀ n ω, h ω * (c n * h ω ^ n) = c n * h ω ^ (n + 1) by
    intros; rw [pow_succ]; ring]
  rw [integral_finset_sum _ (fun n hn =>
    (hi (n + 1) (by have := Finset.mem_range.mp hn; omega)).const_mul (c n))]
  simp_rw [integral_const_mul]
  conv_lhs => arg 2; ext n; rw [show (∫ ω, h ω ^ (n + 1) ∂μ) =
    scalarMoment μ h (n + 1) by rfl]
  have hmoment : ∀ n ∈ Finset.range (L + 1), scalarMoment μ h (n + 1) =
      ∑ k ∈ Finset.range (L + 1), (n.choose k : ℂ) *
        scalarCumulant (scalarMoment μ h) k * scalarMoment μ h (n - k) := by
    intro n hn
    exact scalarCumulant_moment_of_le _ (scalarMoment_zero μ h)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
  trans ∑ n ∈ Finset.range (L + 1), c n *
      ∑ k ∈ Finset.range (L + 1), (n.choose k : ℂ) *
        scalarCumulant (scalarMoment μ h) k * scalarMoment μ h (n - k)
  · apply Finset.sum_congr rfl
    intro n hn
    rw [hmoment n hn]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp_rw [cumulantPolynomial_derivative_eval]
    rw [integral_finset_sum _ (fun n hn =>
      (hi (n - k) (by have := Finset.mem_range.mp hn; omega)).const_mul
        (c n * (n.descFactorial k : ℂ)))]
    simp_rw [integral_const_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have heq := descFactorial_div_factorial n k
    unfold scalarMoment
    calc
      c n * ((n.choose k : ℂ) * scalarCumulant (fun n => ∫ ω, h ω ^ n ∂μ) k *
          ∫ ω, h ω ^ (n - k) ∂μ) =
          scalarCumulant (fun n => ∫ ω, h ω ^ n ∂μ) k *
            ((n.descFactorial k : ℂ) / (k.factorial : ℂ)) *
              (c n * ∫ ω, h ω ^ (n - k) ∂μ) := by rw [heq]; ring
      _ = _ := by ring

end RandomVariable
end PolynomialWigner
