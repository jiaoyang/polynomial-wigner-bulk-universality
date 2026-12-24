import PolynomialWigner.ScalarCumulant
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quantitative Taylor remainders used in entry cumulant expansions

All estimates below are consequences of Taylor's theorem and actual moment
bounds. The segment derivative bound is supplied locally, so the statements
also apply when global derivatives of a resolvent are unbounded.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace PolynomialWigner

/-- The ordinary Taylor polynomial at zero, evaluated on a real argument. -/
def scalarTaylor (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹ * x ^ k) • iteratedDeriv k f 0

private theorem iteratedDerivWithin_Icc_eq {f : ℝ → ℂ} {n k : ℕ} {a b y : ℝ}
    (hf : ContDiff ℝ n f) (hk : k ≤ n) (hab : a < b) (hy : y ∈ Icc a b) :
    iteratedDerivWithin k f (Icc a b) y = iteratedDeriv k f y := by
  unfold iteratedDerivWithin iteratedDeriv
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab)
    (hf.of_le (by exact_mod_cast hk)).contDiffAt hy]

/-- Taylor's quantitative remainder on the positive segment from zero. -/
theorem scalarTaylor_remainder_nonneg {f : ℝ → ℂ} {n : ℕ} {x C : ℝ}
    (hf : ContDiff ℝ (n + 1) f) (hx : 0 ≤ x)
    (hC : ∀ y ∈ Icc 0 x, ‖iteratedDeriv (n + 1) f y‖ ≤ C) :
    ‖f x - scalarTaylor f n x‖ ≤ C * x ^ (n + 1) / (n.factorial : ℝ) := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    have hz : scalarTaylor f n 0 = f 0 := by
      unfold scalarTaylor
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hj0
        simp [zero_pow hj0]
      · intro h0
        exact (h0 (by simp)).elim
    simp [hz]
  have ht := taylor_mean_remainder_bound (f := f) (n := n) (a := 0) (b := x)
    hx hf.contDiffOn (show x ∈ Icc 0 x by exact ⟨hx, le_rfl⟩)
    (fun y hy => by
      rw [iteratedDerivWithin_Icc_eq (n := n + 1) (k := n + 1) hf le_rfl h hy]
      exact hC y hy)
  have heq : taylorWithinEval f n (Icc 0 x) 0 x = scalarTaylor f n x := by
    rw [taylor_within_apply]
    unfold scalarTaylor
    apply Finset.sum_congr rfl
    intro k hk
    rw [sub_zero, iteratedDerivWithin_Icc_eq (n := n + 1) (k := k) hf
      (by have := Finset.mem_range.mp hk; omega) h (show (0 : ℝ) ∈ Icc 0 x by exact ⟨le_rfl, hx⟩)]
  simpa only [heq, sub_zero] using ht

/-- Reflection of the Taylor polynomial, needed for negative entries. -/
theorem scalarTaylor_neg (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    scalarTaylor (fun y => f (-y)) n (-x) = scalarTaylor f n x := by
  unfold scalarTaylor
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDeriv_comp_neg, neg_zero, smul_smul]
  congr 1
  rw [mul_assoc, ← mul_pow]
  simp

/-- Taylor remainder with a derivative bound on the symmetric interval
containing the segment from zero to `x`; valid for either sign of the entry. -/
theorem scalarTaylor_remainder {f : ℝ → ℂ} {n : ℕ} {x C : ℝ}
    (hf : ContDiff ℝ (n + 1) f)
    (hC : ∀ y, |y| ≤ |x| → ‖iteratedDeriv (n + 1) f y‖ ≤ C) :
    ‖f x - scalarTaylor f n x‖ ≤ C * |x| ^ (n + 1) / (n.factorial : ℝ) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    apply scalarTaylor_remainder_nonneg hf hx
    intro y hy
    apply hC y
    simpa only [abs_of_nonneg hy.1, abs_of_nonneg hx] using hy.2
  · have hn : 0 ≤ -x := by linarith
    have hf' : ContDiff ℝ (n + 1) (fun y => f (-y)) := hf.comp contDiff_neg
    have ht := scalarTaylor_remainder_nonneg (f := fun y => f (-y)) hf' hn
      (C := C) (fun y hy => by
        rw [iteratedDeriv_comp_neg, norm_smul]
        simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
        apply hC (-y)
        simpa only [abs_neg, abs_of_nonneg hy.1, abs_of_neg (lt_of_not_ge hx)] using hy.2)
    simpa only [neg_neg, scalarTaylor_neg, abs_of_neg (lt_of_not_ge hx)] using ht

/-- Taylor coefficients, in the coefficient convention of `cumulantPolynomial`. -/
def scalarTaylorCoefficient (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

private theorem iteratedDeriv_add_apply (f : ℝ → ℂ) (j k : ℕ) (x : ℝ) :
    iteratedDeriv j (iteratedDeriv k f) x = iteratedDeriv (j + k) f x := by
  simp only [iteratedDeriv_eq_iterate]
  rw [Function.iterate_add_apply]

theorem factorial_inv_mul_descFactorial (j k : ℕ) :
    ((k + j).factorial : ℂ)⁻¹ * ((k + j).descFactorial k : ℂ) =
      (j.factorial : ℂ)⁻¹ := by
  have heq : (j.factorial : ℂ) * ((k + j).descFactorial k : ℂ) =
      ((k + j).factorial : ℂ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_right k j))
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hkj : ((k + j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + j)
  field_simp
  linear_combination heq

/-- Differentiating the Taylor polynomial is exactly the Taylor polynomial of
the corresponding derivative. This identifies the analytic and algebraic
polynomials in the cumulant remainder proof. -/
theorem cumulantPolynomial_derivative_taylor (f : ℝ → ℂ) (L k : ℕ) (hk : k ≤ L) (x : ℝ) :
    (Polynomial.derivative^[k] (cumulantPolynomial (scalarTaylorCoefficient f) L)).eval (x : ℂ) =
      scalarTaylor (iteratedDeriv k f) (L - k) x := by
  rw [cumulantPolynomial_derivative_eval]
  let g : ℕ → ℂ := fun n => scalarTaylorCoefficient f n * (n.descFactorial k : ℂ) *
    (x : ℂ) ^ (n - k)
  change (∑ n ∈ Finset.range (L + 1), g n) = _
  have hL : L + 1 = k + (L - k + 1) := by omega
  rw [hL, Finset.sum_range_add]
  have hz : ∑ n ∈ Finset.range k, g n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnk := Finset.mem_range.mp hn
    simp [g, Nat.descFactorial_eq_zero_iff_lt.mpr hnk]
  rw [hz, zero_add]
  unfold scalarTaylor
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [g, scalarTaylorCoefficient]
  rw [Nat.add_sub_cancel_left, iteratedDeriv_add_apply]
  rw [show k + j = j + k by omega]
  have hc := factorial_inv_mul_descFactorial j k
  rw [add_comm k j] at hc
  calc
    ((↑(j + k).factorial)⁻¹ * iteratedDeriv (j + k) f 0) *
        ↑((j + k).descFactorial k) * (x : ℂ) ^ j =
        ((↑(j + k).factorial)⁻¹ * ↑((j + k).descFactorial k)) *
          iteratedDeriv (j + k) f 0 * (x : ℂ) ^ j := by ring
    _ = (j.factorial : ℂ)⁻¹ * iteratedDeriv (j + k) f 0 * (x : ℂ) ^ j := by rw [hc]
    _ = _ := by
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_pow]
      ring

/-- The Taylor error for every derivative appearing in a cumulant expansion,
with the exact total discarded entry degree. -/
theorem cumulantPolynomial_derivative_error {f : ℝ → ℂ} {L k : ℕ} (hk : k ≤ L)
    {x C : ℝ} (hf : ContDiff ℝ (L + 1) f)
    (hC : ∀ y, |y| ≤ |x| → ‖iteratedDeriv (L + 1) f y‖ ≤ C) :
    ‖iteratedDeriv k f x -
      (Polynomial.derivative^[k] (cumulantPolynomial (scalarTaylorCoefficient f) L)).eval (x : ℂ)‖ ≤
        C * |x| ^ (L - k + 1) / ((L - k).factorial : ℝ) := by
  rw [cumulantPolynomial_derivative_taylor f L k hk]
  have hf' : ContDiff ℝ (L - k + 1 : ℕ) (iteratedDeriv k f) := by
    rw [iteratedDeriv_eq_iterate]
    apply ContDiff.iterate_deriv' (L - k + 1) k
    simpa [show L - k + 1 + k = L + 1 by omega] using hf
  apply scalarTaylor_remainder (n := L - k) hf'
  intro y hy
  rw [iteratedDeriv_add_apply, show L - k + 1 + k = L + 1 by omega]
  exact hC y hy

section ExpectedRemainder
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (h : Ω → ℂ)

/-- The actual error in the scalar cumulant expansion. `F k` is the `k`th
derivative of the test function evaluated at the entry; the algebraic estimate
also applies to arbitrary supplied jets. -/
def scalarCumulantRemainder (f : Ω → ℂ) (F : ℕ → Ω → ℂ) (L : ℕ) : ℂ :=
  (∫ ω, h ω * f ω ∂μ) - ∑ k ∈ Finset.range (L + 1),
    scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) * ∫ ω, F k ω ∂μ

/-- Exact remainder decomposition obtained by subtracting the proved
polynomial cumulant formula. No smooth cumulant identity is assumed. -/
theorem scalarCumulantRemainder_eq (f : Ω → ℂ) (F : ℕ → Ω → ℂ)
    (c : ℕ → ℂ) (L : ℕ)
    (hi : ∀ n, n ≤ L + 1 → Integrable (fun ω => h ω ^ n) μ)
    (hf : Integrable (fun ω => h ω * f ω) μ)
    (hF : ∀ k, k ≤ L → Integrable (F k) μ) :
    scalarCumulantRemainder μ h f F L =
      (∫ ω, h ω * (f ω - (cumulantPolynomial c L).eval (h ω)) ∂μ) -
        ∑ k ∈ Finset.range (L + 1),
          scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) *
            ∫ ω, F k ω - (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ := by
  have hP := cumulantPolynomial_weighted_integrable μ h c L hi
  have hDP k := cumulantPolynomial_integrable μ h c L k
    (fun n hn => hi n (hn.trans (Nat.le_succ L)))
  simp_rw [mul_sub]
  rw [integral_sub hf hP]
  have hdiff : ∀ k ∈ Finset.range (L + 1),
      (∫ ω, F k ω - (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ) =
        (∫ ω, F k ω ∂μ) -
          ∫ ω, (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ := by
    intro k hk
    exact integral_sub (hF k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (hDP k)
  have hs : (∑ k ∈ Finset.range (L + 1),
          scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) *
            ∫ ω, F k ω - (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ) =
      (∑ k ∈ Finset.range (L + 1),
          scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) * ∫ ω, F k ω ∂μ) -
        ∑ k ∈ Finset.range (L + 1),
          scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ) *
            ∫ ω, (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω) ∂μ := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdiff k hk, mul_sub]
  rw [hs, scalarCumulant_polynomial μ h c L hi]
  unfold scalarCumulantRemainder
  ring

/-- Quantitative scalar cumulant remainder in terms of local approximation
errors for a polynomial and its derivatives. Applying `scalarTaylor_remainder`
to the test function and each derivative supplies precisely these errors. -/
theorem norm_scalarCumulantRemainder_le (f : Ω → ℂ) (F : ℕ → Ω → ℂ)
    (c : ℕ → ℂ) (L : ℕ) (A : Ω → ℝ) (B : ℕ → Ω → ℝ)
    (hi : ∀ n, n ≤ L + 1 → Integrable (fun ω => h ω ^ n) μ)
    (hf : Integrable (fun ω => h ω * f ω) μ)
    (hF : ∀ k, k ≤ L → Integrable (F k) μ)
    (hA : Integrable (fun ω => ‖h ω‖ * A ω) μ)
    (hB : ∀ k, k ≤ L → Integrable (B k) μ)
    (ha : ∀ ω, ‖f ω - (cumulantPolynomial c L).eval (h ω)‖ ≤ A ω)
    (hb : ∀ k, k ≤ L → ∀ ω,
      ‖F k ω - (Polynomial.derivative^[k] (cumulantPolynomial c L)).eval (h ω)‖ ≤ B k ω) :
    ‖scalarCumulantRemainder μ h f F L‖ ≤
      (∫ ω, ‖h ω‖ * A ω ∂μ) + ∑ k ∈ Finset.range (L + 1),
        ‖scalarCumulant (scalarMoment μ h) k / (k.factorial : ℂ)‖ * ∫ ω, B k ω ∂μ := by
  rw [scalarCumulantRemainder_eq μ h f F c L hi hf hF]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply norm_integral_le_of_norm_le hA
    apply Filter.Eventually.of_forall
    intro ω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha ω) (norm_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le (hB k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    exact Filter.Eventually.of_forall (hb k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- Smooth scalar cumulant expansion at every truncation order, with a fully
proved Taylor remainder bound. Each term has total entry degree `L+2`:
the differentiated-error moment has degree `L-k+1`, and its cumulant has
order `k+1`. No moment-generating function or analyticity is required. -/
theorem scalar_smooth_cumulant_expansion (X : Ω → ℝ) (f : ℝ → ℂ) (L : ℕ) (C : ℝ)
    (hX : Measurable X)
    (hf : ContDiff ℝ (L + 1) f)
    (hderiv : ∀ x, ‖iteratedDeriv (L + 1) f x‖ ≤ C)
    (hi : ∀ n, n ≤ L + 2 → Integrable (fun ω => |X ω| ^ n) μ)
    (hif : Integrable (fun ω => (X ω : ℂ) * f (X ω)) μ)
    (hiF : ∀ k, k ≤ L → Integrable (fun ω => iteratedDeriv k f (X ω)) μ) :
    ∃ R : ℂ,
      (∫ ω, (X ω : ℂ) * f (X ω) ∂μ) =
        (∑ k ∈ Finset.range (L + 1),
          scalarCumulant (scalarMoment μ (fun ω => (X ω : ℂ))) k / (k.factorial : ℂ) *
            ∫ ω, iteratedDeriv k f (X ω) ∂μ) + R ∧
      ‖R‖ ≤ C / (L.factorial : ℝ) * (∫ ω, |X ω| ^ (L + 2) ∂μ) +
        ∑ k ∈ Finset.range (L + 1),
          ‖scalarCumulant (scalarMoment μ (fun ω => (X ω : ℂ))) k / (k.factorial : ℂ)‖ *
            (C / ((L - k).factorial : ℝ) * ∫ ω, |X ω| ^ (L - k + 1) ∂μ) := by
  let H : Ω → ℂ := fun ω => (X ω : ℂ)
  let F : ℕ → Ω → ℂ := fun k ω => iteratedDeriv k f (X ω)
  refine ⟨scalarCumulantRemainder μ H (fun ω => f (X ω)) F L, ?_, ?_⟩
  · unfold scalarCumulantRemainder
    dsimp [H, F]
    ring
  have hipow : ∀ n, n ≤ L + 1 → Integrable (fun ω => H ω ^ n) μ := by
    intro n hn
    apply (hi n (by omega)).mono'
    · exact ((Complex.measurable_ofReal.comp hX).pow_const n).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ω => by simp [H, Complex.norm_real, Real.norm_eq_abs])
  let A : Ω → ℝ := fun ω => C / (L.factorial : ℝ) * |X ω| ^ (L + 1)
  let B : ℕ → Ω → ℝ := fun k ω => C / ((L - k).factorial : ℝ) * |X ω| ^ (L - k + 1)
  have hAeq : (fun ω => ‖H ω‖ * A ω) =
      (fun ω => C / (L.factorial : ℝ) * |X ω| ^ (L + 2)) := by
    funext ω
    simp only [H, A, Complex.norm_real, Real.norm_eq_abs]
    rw [show L + 2 = (L + 1) + 1 by omega, pow_succ]
    ring
  have hA : Integrable (fun ω => ‖H ω‖ * A ω) μ := by
    rw [hAeq]
    exact (hi (L + 2) le_rfl).const_mul _
  have hB : ∀ k, k ≤ L → Integrable (B k) μ := by
    intro k hk
    exact (hi (L - k + 1) (by omega)).const_mul _
  have ha : ∀ ω, ‖f (X ω) - (cumulantPolynomial (scalarTaylorCoefficient f) L).eval (H ω)‖ ≤ A ω := by
    intro ω
    have he := cumulantPolynomial_derivative_error (k := 0) (Nat.zero_le L) hf
      (x := X ω) (C := C) (fun y _ => hderiv y)
    simpa only [Nat.sub_zero, Function.iterate_zero_apply, iteratedDeriv_zero,
      A, H, div_mul_eq_mul_div] using he
  have hb : ∀ k, k ≤ L → ∀ ω,
      ‖F k ω - (Polynomial.derivative^[k]
        (cumulantPolynomial (scalarTaylorCoefficient f) L)).eval (H ω)‖ ≤ B k ω := by
    intro k hk ω
    have he := cumulantPolynomial_derivative_error hk hf
      (x := X ω) (C := C) (fun y _ => hderiv y)
    simpa only [F, B, H, div_mul_eq_mul_div] using he
  have he := norm_scalarCumulantRemainder_le μ H (fun ω => f (X ω)) F
    (scalarTaylorCoefficient f) L A B hipow hif hiF hA hB ha hb
  rw [hAeq, integral_const_mul] at he
  simp_rw [B, integral_const_mul] at he
  exact he

end ExpectedRemainder

end PolynomialWigner
