import PolynomialWigner.Stochastic

/-! Uniform Markov bounds for deterministic spectral parameter families.
Only a single polynomial loss is needed in arbitrarily high moments. -/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
set_option maxHeartbeats 500000

theorem uniform_norm_tail_of_polynomial_even_moments
    {ι : ℕ → Type*} (A : ∀N,ι N→Ω→ℂ) (a : ∀N,ι N→ℝ)
    (ha : ∀ᶠ N : ℕ in atTop,∀u,0<a N u)
    (hm : ∀q : ℕ,0<q → ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀u,
      Integrable (fun ω=>‖A N u ω‖^(2*q)) μ ∧
      (∫ω,‖A N u ω‖^(2*q) ∂μ)≤C*(N+1:ℝ)*(a N u)^(2*q))
    {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N : ℕ in atTop,∀u,
      μ {ω | (N+1:ℝ)^ε*a N u<‖A N u ω‖}≤ENNReal.ofReal ((N+1:ℝ)^(-D)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (1:ℝ) ((D+2)/(2*ε)))
  have hqpos : 0<q := by
    have hh : (1:ℝ)<q := (le_max_left _ _).trans_lt hq
    exact_mod_cast (lt_trans zero_lt_one hh)
  have hpower : D+2≤ε*((2*q:ℕ):ℝ) := by
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2*ε)).mp
      ((le_max_right _ _).trans_lt hq)
    push_cast
    nlinarith
  obtain ⟨C,hC,hmom⟩ := hm q hqpos
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge C
  filter_upwards [ha,hmom,eventually_ge_atTop n₀] with N haN hmN hN
  intro u
  have hn : (0:ℝ)<N+1 := by positivity
  have hn1 : (1:ℝ)≤N+1 := by have hh : (0:ℝ)≤N := Nat.cast_nonneg N; linarith
  have hCN : C≤N+1 := hn₀.trans (by exact_mod_cast (Nat.le_succ_of_le hN))
  have hth : 0<(N+1:ℝ)^ε*a N u := mul_pos (Real.rpow_pos_of_pos hn _) (haN u)
  have hmark := measure_abs_gt_le_moment (fun ω=>‖A N u ω‖) (2*q) hth
    (by simpa only [abs_of_nonneg (norm_nonneg _)] using (hmN u).1)
  simp only [abs_of_nonneg (norm_nonneg _)] at hmark
  calc
    _ ≤ ENNReal.ofReal ((∫ω,‖A N u ω‖^(2*q) ∂μ)/((N+1:ℝ)^ε*a N u)^(2*q)) := hmark
    _ ≤ ENNReal.ofReal ((C*(N+1:ℝ)*(a N u)^(2*q))/((N+1:ℝ)^ε*a N u)^(2*q)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hmN u).2 (pow_nonneg hth.le _))
    _ = ENNReal.ofReal ((C*(N+1:ℝ))/((N+1:ℝ)^ε)^(2*q)) := by
      congr 1
      rw [mul_pow,mul_div_mul_right _ _ (pow_ne_zero _ (haN u).ne')]
    _ ≤ ENNReal.ofReal (((N+1:ℝ)^2)/((N+1:ℝ)^ε)^(2*q)) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hCN hn.le
    _ = ENNReal.ofReal ((N+1:ℝ)^(2-ε*((2*q:ℕ):ℝ))) := by
      rw [Real.rpow_sub hn,Real.rpow_mul_natCast hn.le]
      norm_num
    _ ≤ ENNReal.ofReal ((N+1:ℝ)^(-D)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))

end PolynomialWigner
