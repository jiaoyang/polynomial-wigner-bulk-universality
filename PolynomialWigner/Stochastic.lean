import PolynomialWigner.Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High moments and stochastic domination

This file proves the Markov step used after the high-moment estimate in Section 3.
The analytic moment estimates themselves are not hypotheses hidden in a definition:
their precise, separate obligation appears in `stochasticallyDominated_of_moments`.
-/

noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter

namespace PolynomialWigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A quantitative high-moment Markov bound, retaining integrability explicitly. -/
theorem measure_abs_gt_le_moment [IsFiniteMeasure μ] (f : Ω → ℝ)
    (p : ℕ) {t : ℝ} (ht : 0 < t)
    (hf : Integrable (fun ω => |f ω| ^ p) μ) :
    μ {ω | t < |f ω|} ≤
      ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂μ) / t ^ p) := by
  have hint : 0 ≤ ∫ ω, |f ω| ^ p ∂μ :=
    integral_nonneg (fun ω => pow_nonneg (abs_nonneg _) _)
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg hint (pow_nonneg ht.le _))]
  apply (le_div_iff₀ (pow_pos ht p)).2
  have hset : {ω | t < |f ω|} ⊆ {ω | t ^ p ≤ |f ω| ^ p} := by
    intro ω hω
    exact pow_le_pow_left₀ ht.le hω.le p
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => pow_nonneg (abs_nonneg (f ω)) p)) hf (t ^ p)
  exact (mul_le_mul_of_nonneg_right (measureReal_mono hset)
    (pow_nonneg ht.le p)).trans (by simpa [mul_comm] using hm)

/-- Uniform bounds on arbitrarily high normalized moments imply stochastic domination.

The constants may depend on the moment order, and each bound need only hold for
sufficiently large matrix size. This is the high-moment/Markov implication used
at the end of the proof of Proposition 3.4. -/
theorem stochasticallyDominated_of_unbounded_moments [IsFiniteMeasure μ]
    (A : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm : ∀ q : ℕ, ∃ p : ℕ, q ≤ p ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      Integrable (fun ω => |A N ω / a N| ^ p) μ ∧
        (∫ ω, |A N ω / a N| ^ p ∂μ) ≤ C) :
    StochasticallyDominated μ A a := by
  refine ⟨ha, ?_⟩
  intro ε D hε hD
  obtain ⟨q, hq⟩ := exists_nat_gt ((D + 1) / ε)
  obtain ⟨p, hqp, C, hC, hmoment⟩ := hm q
  have hpower : D + 1 ≤ ε * (p : ℝ) := by
    have := (div_lt_iff₀ hε).mp hq
    have : (q : ℝ) ≤ p := by exact_mod_cast hqp
    nlinarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge C
  filter_upwards [ha, hmoment, eventually_ge_atTop (max n₀ 1)] with N haN hmN hN
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast (le_max_right n₀ 1).trans hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hCN : C ≤ (N : ℝ) := hn₀.trans (by exact_mod_cast (le_max_left n₀ 1).trans hN)
  have hthreshold : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNpos ε
  have hset : {ω | |A N ω| > (N : ℝ) ^ ε * a N} =
      {ω | (N : ℝ) ^ ε < |A N ω / a N|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [abs_div, abs_of_pos haN, lt_div_iff₀ haN]
  rw [hset]
  calc
    μ {ω | (N : ℝ) ^ ε < |A N ω / a N|} ≤
        ENNReal.ofReal ((∫ ω, |A N ω / a N| ^ p ∂μ) / ((N : ℝ) ^ ε) ^ p) :=
      measure_abs_gt_le_moment _ p hthreshold hmN.1
    _ ≤ ENNReal.ofReal (C / ((N : ℝ) ^ ε) ^ p) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmN.2 (pow_nonneg hthreshold.le p))
    _ ≤ ENNReal.ofReal ((N : ℝ) / ((N : ℝ) ^ ε) ^ p) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCN (pow_nonneg hthreshold.le p))
    _ = ENNReal.ofReal ((N : ℝ) ^ (1 - ε * (p : ℝ))) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_mul_natCast hNpos.le]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith

/-- The common formulation of the high-moment criterion, with all natural moments. -/
theorem stochasticallyDominated_of_moments [IsFiniteMeasure μ]
    (A : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      Integrable (fun ω => |A N ω / a N| ^ p) μ ∧
        (∫ ω, |A N ω / a N| ^ p ∂μ) ≤ C) :
    StochasticallyDominated μ A a := by
  apply stochasticallyDominated_of_unbounded_moments A a ha
  intro q
  exact ⟨q, le_rfl, hm q⟩

/-- Even moments suffice, as in the `2q`-moment estimate of Proposition 3.4. -/
theorem stochasticallyDominated_of_even_moments [IsFiniteMeasure μ]
    (A : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hm : ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      Integrable (fun ω => |A N ω / a N| ^ (2 * q)) μ ∧
        (∫ ω, |A N ω / a N| ^ (2 * q) ∂μ) ≤ C) :
    StochasticallyDominated μ A a := by
  apply stochasticallyDominated_of_unbounded_moments A a ha
  intro q
  exact ⟨2 * q, by omega, hm q⟩

/-- Stochastic domination is preserved under an eventual pointwise bound and an
eventual increase of the comparison scale. -/
theorem StochasticallyDominated.mono {A B : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hB : StochasticallyDominated μ B b)
    (hAB : ∀ᶠ N in atTop, ∀ ω, |A N ω| ≤ |B N ω|)
    (hba : ∀ᶠ N in atTop, b N ≤ a N) :
    StochasticallyDominated μ A a := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hB.1, hba] with N hb hbaN using hb.trans_le hbaN
  · intro ε D hε hD
    filter_upwards [hB.2 ε D hε hD, hAB, hba] with N hprob hABN hbaN
    refine (measure_mono ?_).trans hprob
    intro ω hω
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left hbaN (Real.rpow_nonneg (Nat.cast_nonneg N) ε))
      (lt_of_lt_of_le hω (hABN ω))

/-- A deterministic bound by the scale is, in particular, stochastic domination. -/
theorem stochasticallyDominated_of_bound (A : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, 0 < a N)
    (hA : ∀ᶠ N in atTop, ∀ ω, |A N ω| ≤ a N) :
    StochasticallyDominated μ A a := by
  refine ⟨ha, ?_⟩
  intro ε D hε hD
  filter_upwards [ha, hA, eventually_ge_atTop 1] with N haN hAN hN
  have hpow : 1 ≤ (N : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hN) hε.le
  have hset : {ω | |A N ω| > (N : ℝ) ^ ε * a N} = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro ω hω
    have : |A N ω| ≤ (N : ℝ) ^ ε * a N :=
      (hAN ω).trans (by simpa using mul_le_mul_of_nonneg_right hpow haN.le)
    exact (not_lt_of_ge this) hω
  simp [hset]

/-- Absorb a union of two polynomial probability bounds by paying one power of N. -/
theorem two_polynomial_tails_le {N : ℕ} (hN : 2 ≤ N) (D : ℝ) :
    ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) +
      ENNReal.ofReal ((N : ℝ) ^ (-(D + 1))) ≤
        ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpow : 0 ≤ (N : ℝ) ^ (-(D + 1)) := Real.rpow_nonneg hNpos.le _
  rw [← ENNReal.ofReal_add hpow hpow]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(D + 1) = -D - 1 by ring, Real.rpow_sub hNpos, Real.rpow_one,
    ← add_div]
  apply (div_le_iff₀ hNpos).2
  nlinarith [Real.rpow_nonneg hNpos.le (-D)]

/-- Addition preserves stochastic domination, with the sum of the deterministic scales. -/
theorem StochasticallyDominated.add {A B : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) (hB : StochasticallyDominated μ B b) :
    StochasticallyDominated μ (fun N ω => A N ω + B N ω) (fun N => a N + b N) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hA.1, hB.1] with N ha hb using add_pos ha hb
  · intro ε D hε hD
    have hD1 : 0 < D + 1 := by linarith
    filter_upwards [hA.2 ε (D + 1) hε hD1, hB.2 ε (D + 1) hε hD1,
      eventually_ge_atTop 2] with N hAN hBN hN
    have hset : {ω | |A N ω + B N ω| > (N : ℝ) ^ ε * (a N + b N)} ⊆
        {ω | |A N ω| > (N : ℝ) ^ ε * a N} ∪
          {ω | |B N ω| > (N : ℝ) ^ ε * b N} := by
      intro ω hω
      by_contra hn
      have hna : |A N ω| ≤ (N : ℝ) ^ ε * a N := by
        simpa only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] using (not_or.mp hn).1
      have hnb : |B N ω| ≤ (N : ℝ) ^ ε * b N := by
        simpa only [Set.mem_setOf_eq, not_lt] using (not_or.mp hn).2
      have hsum := (abs_add (A N ω) (B N ω)).trans (add_le_add hna hnb)
      have : |A N ω + B N ω| ≤ (N : ℝ) ^ ε * (a N + b N) := by
        simpa only [mul_add] using hsum
      exact (not_lt_of_ge this) hω
    exact (measure_mono hset).trans ((measure_union_le _ _).trans
      ((add_le_add hAN hBN).trans (two_polynomial_tails_le hN D)))

/-- Multiplication preserves stochastic domination, with the product scale. -/
theorem StochasticallyDominated.mul {A B : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) (hB : StochasticallyDominated μ B b) :
    StochasticallyDominated μ (fun N ω => A N ω * B N ω) (fun N => a N * b N) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hA.1, hB.1] with N ha hb using mul_pos ha hb
  · intro ε D hε hD
    have hε2 : 0 < ε / 2 := by linarith
    have hD1 : 0 < D + 1 := by linarith
    filter_upwards [hA.2 (ε / 2) (D + 1) hε2 hD1,
      hB.2 (ε / 2) (D + 1) hε2 hD1, hA.1, hB.1,
      eventually_ge_atTop 2] with N hAN hBN haN hbN hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hpow : 0 ≤ (N : ℝ) ^ (ε / 2) := Real.rpow_nonneg hNpos.le _
    have hset : {ω | |A N ω * B N ω| > (N : ℝ) ^ ε * (a N * b N)} ⊆
        {ω | |A N ω| > (N : ℝ) ^ (ε / 2) * a N} ∪
          {ω | |B N ω| > (N : ℝ) ^ (ε / 2) * b N} := by
      intro ω hω
      by_contra hn
      have hna : |A N ω| ≤ (N : ℝ) ^ (ε / 2) * a N := not_lt.mp (not_or.mp hn).1
      have hnb : |B N ω| ≤ (N : ℝ) ^ (ε / 2) * b N := not_lt.mp (not_or.mp hn).2
      have hmul := mul_le_mul hna hnb (abs_nonneg _) (mul_nonneg hpow haN.le)
      have heq : ((N : ℝ) ^ (ε / 2) * a N) * ((N : ℝ) ^ (ε / 2) * b N) =
          (N : ℝ) ^ ε * (a N * b N) := by
        calc
          _ = ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) * (a N * b N) := by ring
          _ = (N : ℝ) ^ (ε / 2 + ε / 2) * (a N * b N) := by rw [Real.rpow_add hNpos]
          _ = _ := by congr 2; ring
      rw [← abs_mul, heq] at hmul
      exact (not_lt_of_ge hmul) hω
    exact (measure_mono hset).trans ((measure_union_le _ _).trans
      ((add_le_add hAN hBN).trans (two_polynomial_tails_le hN D)))

/-- Every fixed natural power preserves stochastic domination. -/
theorem StochasticallyDominated.pow {A : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a) (p : ℕ) :
    StochasticallyDominated μ (fun N ω => A N ω ^ p) (fun N => a N ^ p) := by
  induction p with
  | zero =>
    simpa only [pow_zero] using stochasticallyDominated_of_bound
      (μ := μ) (fun _ _ => 1) (fun _ => 1)
      (Eventually.of_forall (fun _ => zero_lt_one))
      (Eventually.of_forall (fun _ _ => by simp))
  | succ p ih =>
    simpa only [pow_succ] using (_root_.PolynomialWigner.StochasticallyDominated.mul ih) hA

/-- Splitting at a deterministic threshold turns a small tail probability and a
global bound into a bound on the expected absolute value. -/
theorem integral_abs_le_threshold_add_tail [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f μ)
    {t M δ : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbound : ∀ ω, |f ω| ≤ M)
    (htail : μ {ω | t < |f ω|} ≤ ENNReal.ofReal δ) :
    (∫ ω, |f ω| ∂μ) ≤ t + M * δ := by
  let s := {ω | t < |f ω|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp hf)
  have htailR : μ.real s ≤ δ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
  have hsbound : (∫ ω in s, |f ω| ∂μ) ≤ M * μ.real s := by
    have hn := norm_setIntegral_le_of_norm_le_const (f := fun ω => |f ω|) (C := M)
      (measure_lt_top μ s)
      (fun ω (_hω : ω ∈ s) => (by simpa only [Real.norm_eq_abs, abs_abs] using hbound ω))
    exact (le_abs_self _).trans hn
  have hc : (∫ ω in sᶜ, |f ω| ∂μ) ≤ t * μ.real sᶜ := by
    have hn := norm_setIntegral_le_of_norm_le_const (f := fun ω => |f ω|) (C := t)
      (measure_lt_top μ sᶜ)
      (fun ω (hω : ω ∈ sᶜ) => (by
        simp only [Real.norm_eq_abs, abs_abs]
        exact not_lt.mp hω))
    exact (le_abs_self _).trans hn
  calc
    (∫ ω, |f ω| ∂μ) = (∫ ω in s, |f ω| ∂μ) + (∫ ω in sᶜ, |f ω| ∂μ) :=
      (integral_add_compl hs hfi.abs).symm
    _ ≤ M * μ.real s + t * μ.real sᶜ := add_le_add hsbound hc
    _ ≤ M * δ + t * 1 := add_le_add
      (mul_le_mul_of_nonneg_left htailR hM)
      (mul_le_mul_of_nonneg_left measureReal_le_one ht)
    _ = t + M * δ := by ring

/-- Stochastic domination plus a deterministic polynomial bound controls the
expectation. This is the truncation argument needed when passing polynomially
bounded finite-N resolvent errors to expectations in the loop hierarchy. -/
theorem StochasticallyDominated.integral_abs_le [IsProbabilityMeasure μ]
    {A : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hA : StochasticallyDominated μ A a)
    (hm : ∀ᶠ N in atTop, Measurable (A N) ∧ Integrable (A N) μ)
    (C : ℝ) (hbound : ∀ᶠ N in atTop, ∀ ω, |A N ω| ≤ (N : ℝ) ^ C * a N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, (∫ ω, |A N ω| ∂μ) ≤ 2 * (N : ℝ) ^ ε * a N := by
  let D : ℝ := max C 0 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [hA.1, hA.2 ε D hε hD, hm, hbound, eventually_ge_atTop 1]
    with N haN hprob hmN hboundN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hC : 0 ≤ (N : ℝ) ^ C := Real.rpow_nonneg hNpos.le C
  have hδ : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNpos.le (-D)
  have hεpow : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hCD : C - D ≤ 0 := by dsimp [D]; have := le_max_left C 0; linarith
  have hproduct : (N : ℝ) ^ C * (N : ℝ) ^ (-D) ≤ 1 := by
    rw [← Real.rpow_add hNpos]
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hN1 (show C + -D ≤ 0 by linarith)
  have hsplit := integral_abs_le_threshold_add_tail hmN.1 hmN.2
    (mul_nonneg (Real.rpow_nonneg hNpos.le ε) haN.le)
    (mul_nonneg hC haN.le) hδ hboundN hprob
  calc
    (∫ ω, |A N ω| ∂μ) ≤
        (N : ℝ) ^ ε * a N + ((N : ℝ) ^ C * a N) * (N : ℝ) ^ (-D) := hsplit
    _ ≤ (N : ℝ) ^ ε * a N + a N := by
      apply add_le_add_left
      calc
        ((N : ℝ) ^ C * a N) * (N : ℝ) ^ (-D) =
            ((N : ℝ) ^ C * (N : ℝ) ^ (-D)) * a N := by ring
        _ ≤ 1 * a N := mul_le_mul_of_nonneg_right hproduct haN.le
        _ = a N := one_mul _
    _ ≤ 2 * (N : ℝ) ^ ε * a N := by
      have := mul_le_mul_of_nonneg_right hεpow haN.le
      nlinarith

/-- The expectation estimate also bounds the norm of a complex expectation. -/
theorem StochasticallyDominated.norm_integral_le [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℂ} {a : ℕ → ℝ}
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖) a)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧ Integrable (F N) μ)
    (C : ℝ) (hbound : ∀ᶠ N in atTop, ∀ ω, ‖F N ω‖ ≤ (N : ℝ) ^ C * a N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖∫ ω, F N ω ∂μ‖ ≤ 2 * (N : ℝ) ^ ε * a N := by
  have hm' : ∀ᶠ N in atTop,
      Measurable (fun ω => ‖F N ω‖) ∧ Integrable (fun ω => ‖F N ω‖) μ := by
    filter_upwards [hm] with N hN
    exact ⟨continuous_norm.measurable.comp hN.1, hN.2.norm⟩
  have hb' : ∀ᶠ N in atTop, ∀ ω, |‖F N ω‖| ≤ (N : ℝ) ^ C * a N := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using hbound
  have h := (_root_.PolynomialWigner.StochasticallyDominated.integral_abs_le hF) hm' C hb' hε
  filter_upwards [h] with N hN
  exact norm_integral_le_integral_norm _ |>.trans (by
    simpa only [abs_of_nonneg (norm_nonneg _)] using hN)

/-- A polynomially bounded error that is stochastically dominated by a decaying
power has an expectation tending to zero. All integrability and measurability
requirements are retained. -/
theorem StochasticallyDominated.expectation_tendsto_zero [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : StochasticallyDominated μ (fun N ω => ‖F N ω‖)
      (fun N => (N : ℝ) ^ (-c)))
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧ Integrable (F N) μ)
    (C : ℝ) (hbound : ∀ᶠ N in atTop, ∀ ω,
      ‖F N ω‖ ≤ (N : ℝ) ^ C * (N : ℝ) ^ (-c)) :
    Tendsto (fun N => ∫ ω, F N ω ∂μ) atTop (𝓝 0) := by
  have hc2 : 0 < c / 2 := by linarith
  have h := (_root_.PolynomialWigner.StochasticallyDominated.norm_integral_le hF) hm C hbound hc2
  have hb : ∀ᶠ N in atTop, ‖∫ ω, F N ω ∂μ‖ ≤ 2 * (N : ℝ) ^ (-(c / 2)) := by
    filter_upwards [h, eventually_ge_atTop 1] with N hN hNpos
    have hNR : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNpos)
    calc
      ‖∫ ω, F N ω ∂μ‖ ≤ 2 * (N : ℝ) ^ (c / 2) * (N : ℝ) ^ (-c) := hN
      _ = 2 * (N : ℝ) ^ (-(c / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hNR]
        congr 2
        ring
  apply squeeze_zero_norm' hb
  simpa using ((tendsto_rpow_neg_atTop hc2).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul 2

end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.add
  StochasticallyDominated.expectation_tendsto_zero
  StochasticallyDominated.integral_abs_le
  StochasticallyDominated.mono
  StochasticallyDominated.mul
  StochasticallyDominated.norm_integral_le
  StochasticallyDominated.pow)
end BourgadeHuang
