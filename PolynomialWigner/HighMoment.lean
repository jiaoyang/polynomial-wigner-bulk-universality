import PolynomialWigner.Stochastic

/-!
# Absorbing the high-moment inequality

The proofs below formalize the final Young/Markov step of Proposition 3.4.
They start from the actual integral inequality produced by the cumulant argument;
that cumulant estimate is a separate input, not replaced by a moment bound.
-/

noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter

namespace PolynomialWigner

/-- A pointwise Young inequality with a freely chosen threshold. The half-power
deficit is the one appearing in the final term of (3.60). -/
theorem rpow_sub_half_le {x R p : ℝ} (hx : 0 < x) (hR : 0 < R) (hp : 1 / 2 ≤ p) :
    x ^ (p - 1 / 2) ≤ x ^ p / R + R ^ (2 * p - 1) := by
  have hp' : 0 ≤ p - 1 / 2 := by linarith
  have hpow : 0 ≤ x ^ (p - 1 / 2) := Real.rpow_nonneg hx.le _
  by_cases hxR : x ≤ R ^ (2 : ℕ)
  · have hlo : x ^ (p - 1 / 2) ≤ R ^ (2 * p - 1) := by
      calc
        x ^ (p - 1 / 2) ≤ (R ^ (2 : ℕ)) ^ (p - 1 / 2) :=
          Real.rpow_le_rpow hx.le hxR hp'
        _ = R ^ (2 * p - 1) := by
          rw [← Real.rpow_natCast_mul hR.le]
          congr 1
          norm_num
          ring
    exact hlo.trans (le_add_of_nonneg_left (div_nonneg (Real.rpow_nonneg hx.le p) hR.le))
  · have hRsqrt : R ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (not_le.mp hxR).le
    have hprod : x ^ (p - 1 / 2) * Real.sqrt x = x ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      congr 1
      ring
    have hhi : x ^ (p - 1 / 2) ≤ x ^ p / R := by
      apply (le_div_iff₀ hR).2
      exact (mul_le_mul_of_nonneg_left hRsqrt hpow).trans_eq hprod
    exact hhi.trans (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrating the pointwise Young inequality is the precise substitute for the
Hölder/Young absorption of the half-integer moment in the paper. -/
theorem integral_rpow_sub_half_le {Z : Ω → ℝ} (hZ : ∀ ω, 0 < Z ω)
    {p R : ℝ} (hp : 1 / 2 ≤ p) (hR : 0 < R)
    (hpi : Integrable (fun ω => Z ω ^ p) μ)
    (hhi : Integrable (fun ω => Z ω ^ (p - 1 / 2)) μ) :
    (∫ ω, Z ω ^ (p - 1 / 2) ∂μ) ≤
      (∫ ω, Z ω ^ p ∂μ) / R + R ^ (2 * p - 1) := by
  calc
    (∫ ω, Z ω ^ (p - 1 / 2) ∂μ) ≤
        ∫ ω, Z ω ^ p / R + R ^ (2 * p - 1) ∂μ :=
      integral_mono hhi ((hpi.div_const R).add (integrable_const _))
        (fun ω => rpow_sub_half_le (hZ ω) hR hp)
    _ = _ := by rw [integral_add (hpi.div_const R) (integrable_const _), integral_div]; simp

/-- Explicit absorption of a high moment and its half-order predecessor.
The coefficient of the high moment is one half after the first absorption in
(3.60), and the final `1` bounds the small remainder. -/
theorem high_moment_absorption {Z : Ω → ℝ} (hZ : ∀ ω, 0 < Z ω)
    {p K : ℝ} (hp : 1 / 2 ≤ p) (hK : 0 ≤ K)
    (hpi : Integrable (fun ω => Z ω ^ p) μ)
    (hhi : Integrable (fun ω => Z ω ^ (p - 1 / 2)) μ)
    (h : (∫ ω, Z ω ^ p ∂μ) ≤ (∫ ω, Z ω ^ p ∂μ) / 2 +
      K * (∫ ω, Z ω ^ (p - 1 / 2) ∂μ) + 1) :
    (∫ ω, Z ω ^ p ∂μ) ≤ (4 * K + 1) ^ (2 * p) + 4 := by
  let M := ∫ ω, Z ω ^ p ∂μ
  let L := ∫ ω, Z ω ^ (p - 1 / 2) ∂μ
  let R := 4 * K + 1
  have hM : 0 ≤ M := integral_nonneg (fun ω => Real.rpow_nonneg (hZ ω).le p)
  have hR : 0 < R := by dsimp [R]; positivity
  have hKR : K / R ≤ 1 / 4 := by
    apply (div_le_iff₀ hR).2
    dsimp [R]
    linarith
  have hL : L ≤ M / R + R ^ (2 * p - 1) :=
    integral_rpow_sub_half_le hZ hp hR hpi hhi
  have hKL : K * L ≤ M / 4 + K * R ^ (2 * p - 1) := by
    calc
      K * L ≤ K * (M / R + R ^ (2 * p - 1)) := mul_le_mul_of_nonneg_left hL hK
      _ = (K / R) * M + K * R ^ (2 * p - 1) := by ring
      _ ≤ (1 / 4) * M + K * R ^ (2 * p - 1) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hKR hM) _
      _ = _ := by ring
  have hbound : M ≤ 4 * K * R ^ (2 * p - 1) + 4 := by
    change M ≤ M / 2 + K * L + 1 at h
    linarith
  have hfinal : 4 * K * R ^ (2 * p - 1) ≤ R ^ (2 * p) := by
    calc
      4 * K * R ^ (2 * p - 1) ≤ R * R ^ (2 * p - 1) :=
        mul_le_mul_of_nonneg_right (by dsimp [R]; linarith) (Real.rpow_nonneg hR.le _)
      _ = R ^ (2 * p) := by
        conv_lhs => lhs; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1
        ring
  exact hbound.trans (add_le_add_right hfinal 4)

/-- The complete algebraic absorption of (3.60): both lower moment orders, a
coefficient at most one half, and a remainder at most one are allowed. -/
theorem high_moment_absorption_full {Z : Ω → ℝ} (hZ : ∀ ω, 1 ≤ Z ω)
    {p α B C r : ℝ} (hp : 1 ≤ p) (hα : α ≤ 1 / 2)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : r ≤ 1)
    (hpi : Integrable (fun ω => Z ω ^ p) μ)
    (hli : Integrable (fun ω => Z ω ^ (p - 1)) μ)
    (hhi : Integrable (fun ω => Z ω ^ (p - 1 / 2)) μ)
    (h : (∫ ω, Z ω ^ p ∂μ) ≤ α * (∫ ω, Z ω ^ p ∂μ) +
      B * (∫ ω, Z ω ^ (p - 1) ∂μ) +
      C * (∫ ω, Z ω ^ (p - 1 / 2) ∂μ) + r) :
    (∫ ω, Z ω ^ p ∂μ) ≤ (4 * (B + C) + 1) ^ (2 * p) + 4 := by
  have hZpos : ∀ ω, 0 < Z ω := fun ω => lt_of_lt_of_le zero_lt_one (hZ ω)
  have hM : 0 ≤ ∫ ω, Z ω ^ p ∂μ :=
    integral_nonneg (fun ω => Real.rpow_nonneg (hZpos ω).le p)
  have hlow : (∫ ω, Z ω ^ (p - 1) ∂μ) ≤ ∫ ω, Z ω ^ (p - 1 / 2) ∂μ :=
    integral_mono hli hhi (fun ω => Real.rpow_le_rpow_of_exponent_le (hZ ω) (by linarith))
  apply high_moment_absorption hZpos (by linarith) (add_nonneg hB hC) hpi hhi
  have := mul_le_mul_of_nonneg_left hlow hB
  have := mul_le_mul_of_nonneg_right hα hM
  nlinarith

/-- It is enough that every even moment has the same fixed polynomial growth
`O(N^b)`, with moment-dependent constants. Markov then gives arbitrary tail
powers by choosing the moment order sufficiently large. -/
theorem stochasticallyDominated_of_polynomial_even_moments
    (A : ℕ → Ω → ℝ) (b : ℝ)
    (hm : ∀ q : ℕ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      Integrable (fun ω => |A N ω| ^ (2 * q)) μ ∧
        (∫ ω, |A N ω| ^ (2 * q) ∂μ) ≤ C * (N : ℝ) ^ b) :
    StochasticallyDominated μ A (fun _ => 1) := by
  refine ⟨Eventually.of_forall (fun _ => zero_lt_one), ?_⟩
  intro ε D hε hD
  obtain ⟨q, hq⟩ := exists_nat_gt (max (1 : ℝ) ((D + b + 1) / (2 * ε)))
  have hqpos : 0 < q := by
    have hq1 : (1 : ℝ) < q := (le_max_left _ _).trans_lt hq
    exact_mod_cast (lt_trans zero_lt_one hq1)
  have hpower : D + b + 1 ≤ ε * ((2 * q : ℕ) : ℝ) := by
    have hε2 : 0 < 2 * ε := by linarith
    have := (div_lt_iff₀ hε2).mp ((le_max_right _ _).trans_lt hq)
    push_cast
    nlinarith
  obtain ⟨C, hC, hmoment⟩ := hm q hqpos
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge C
  filter_upwards [hmoment, eventually_ge_atTop (max n₀ 1)] with N hmN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right n₀ 1).trans hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hCN : C ≤ (N : ℝ) := hn₀.trans (by exact_mod_cast (le_max_left n₀ 1).trans hN)
  have hthreshold : 0 < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNpos ε
  simp only [mul_one]
  calc
    μ {ω | |A N ω| > (N : ℝ) ^ ε} ≤
        ENNReal.ofReal ((∫ ω, |A N ω| ^ (2 * q) ∂μ) / ((N : ℝ) ^ ε) ^ (2 * q)) :=
      measure_abs_gt_le_moment _ (2 * q) hthreshold hmN.1
    _ ≤ ENNReal.ofReal ((C * (N : ℝ) ^ b) / ((N : ℝ) ^ ε) ^ (2 * q)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hmN.2 (pow_nonneg hthreshold.le _))
    _ ≤ ENNReal.ofReal (((N : ℝ) * (N : ℝ) ^ b) / ((N : ℝ) ^ ε) ^ (2 * q)) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCN (Real.rpow_nonneg hNpos.le _)) (pow_nonneg hthreshold.le _))
    _ = ENNReal.ofReal ((N : ℝ) ^ ((1 + b) - ε * ((2 * q : ℕ) : ℝ))) := by
      rw [Real.rpow_sub hNpos, Real.rpow_add hNpos, Real.rpow_one,
        Real.rpow_mul_natCast hNpos.le]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith

/-- The final high-moment implication in Proposition 3.4. Starting from the
actual inequality of moments, valid for arbitrarily small exponent losses, this
theorem proves `Z ≺ 1`. The cumulant expansion is not assumed to have already
produced bounded moments: the Young absorption and Markov step are proved here.

The two coefficients in (3.60) have been bounded by a common `C N^ε`, using the
mesoscopic lower bound on η. The coefficient of the top moment has been absorbed
to one half and the vanishing remainder bounded by one. -/
theorem stochasticallyDominated_of_high_moment_inequality
    (Z : ℕ → Ω → ℝ) (hZ : ∀ N ω, 1 ≤ Z N ω)
    (hI : ∀ N q : ℕ, 0 < q →
      Integrable (fun ω => Z N ω ^ (2 * q)) μ ∧
      Integrable (fun ω => Z N ω ^ (((2 * q : ℕ) : ℝ) - 1)) μ ∧
      Integrable (fun ω => Z N ω ^ (((2 * q : ℕ) : ℝ) - 1 / 2)) μ)
    (hm : ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
        (∫ ω, Z N ω ^ (2 * q) ∂μ) ≤ (∫ ω, Z N ω ^ (2 * q) ∂μ) / 2 +
          (C * (N : ℝ) ^ ε) * (∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1) ∂μ) +
          (C * (N : ℝ) ^ ε) * (∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1 / 2) ∂μ) + 1) :
    StochasticallyDominated μ Z (fun _ => 1) := by
  apply stochasticallyDominated_of_polynomial_even_moments Z 1
  intro q hq
  let ε : ℝ := 1 / (4 * (q : ℝ))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, hmoment⟩ := hm q hq ε hε
  let K : ℝ := (8 * C + 1) ^ (4 * q) + 4
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  filter_upwards [hmoment, eventually_ge_atTop 1] with N hmN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hZnonneg : ∀ ω, 0 ≤ Z N ω := fun ω => (zero_le_one.trans (hZ N ω))
  have habs : (fun ω => |Z N ω| ^ (2 * q)) = fun ω => Z N ω ^ (2 * q) := by
    funext ω
    rw [abs_of_nonneg (hZnonneg ω)]
  rw [habs]
  refine ⟨(hI N q hq).1, ?_⟩
  have hcoeff : 0 ≤ C * (N : ℝ) ^ ε := mul_nonneg hC (Real.rpow_nonneg hNpos.le ε)
  have hp : (1 : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * q by omega)
  have hpi : Integrable (fun ω => Z N ω ^ (((2 * q : ℕ) : ℝ))) μ := by
    simpa only [Real.rpow_natCast] using (hI N q hq).1
  have htop := high_moment_absorption_full (hZ N) hp le_rfl hcoeff hcoeff le_rfl
    hpi (hI N q hq).2.1 (hI N q hq).2.2 (by
      simpa only [Real.rpow_natCast, one_div, inv_mul_eq_div] using hmN)
  have htop' : (∫ ω, Z N ω ^ (2 * q) ∂μ) ≤ (8 * C * (N : ℝ) ^ ε + 1) ^ (4 * q) + 4 := by
    have hexp : (2 : ℝ) * ((2 * q : ℕ) : ℝ) = ((4 * q : ℕ) : ℝ) := by push_cast; ring
    rw [hexp] at htop
    simp only [Real.rpow_natCast] at htop
    convert htop using 1
    congr 2
    ring
  have hnε : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hrbase : 8 * C * (N : ℝ) ^ ε + 1 ≤ (8 * C + 1) * (N : ℝ) ^ ε := by nlinarith
  have hreq : ((N : ℝ) ^ ε) ^ (4 * q) = (N : ℝ) := by
    rw [← Real.rpow_mul_natCast hNpos.le]
    have hexp : ε * ((4 * q : ℕ) : ℝ) = 1 := by
      dsimp [ε]
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
  calc
    (∫ ω, Z N ω ^ (2 * q) ∂μ) ≤ (8 * C * (N : ℝ) ^ ε + 1) ^ (4 * q) + 4 := htop'
    _ ≤ ((8 * C + 1) * (N : ℝ) ^ ε) ^ (4 * q) + 4 := by
      apply add_le_add_right
      apply pow_le_pow_left₀
      · positivity
      · exact hrbase
    _ = (8 * C + 1) ^ (4 * q) * N + 4 := by rw [mul_pow, hreq]
    _ ≤ K * (N : ℝ) ^ (1 : ℝ) := by
      dsimp [K]
      rw [Real.rpow_one]
      nlinarith

/-- The mesoscopic lower bound cancels the deterministic powers in a resolvent
coefficient. This includes both denominators appearing in (3.60). -/
theorem one_le_rpow_mul_rpow_of_lower_bound {N η a p : ℝ}
    (hN : 0 < N) (hη : N ^ (-a) ≤ η) (hp : 0 ≤ p) :
    1 ≤ N ^ (a * p) * η ^ p := by
  have hNpow : 0 < N ^ (-a) := Real.rpow_pos_of_pos hN _
  have hηpow : (N ^ (-a)) ^ p ≤ η ^ p := Real.rpow_le_rpow hNpow.le hη hp
  calc
    1 = N ^ (a * p) * (N ^ (-a)) ^ p := by
      rw [← Real.rpow_mul hN.le, ← Real.rpow_add hN]
      simp only [show a * p + -a * p = 0 by ring, Real.rpow_zero]
    _ ≤ N ^ (a * p) * η ^ p :=
      mul_le_mul_of_nonneg_left hηpow (Real.rpow_nonneg hN.le _)

/-- At `η ≥ N^(-2/3)`, the two inverse factors in (3.60) are at most one. -/
theorem mesoscopic_inverse_coefficients {N η : ℝ}
    (hN : 0 < N) (hη : N ^ (-(2 / 3 : ℝ)) ≤ η) :
    1 / (N ^ 2 * η ^ 3) ≤ 1 ∧ 1 / (N * η ^ (3 / 2 : ℝ)) ≤ 1 := by
  have h1 := one_le_rpow_mul_rpow_of_lower_bound hN hη (show (0 : ℝ) ≤ 3 by norm_num)
  have h2 := one_le_rpow_mul_rpow_of_lower_bound hN hη (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  norm_num [Real.rpow_natCast] at h1 h2
  constructor
  · have hr : η ^ (3 : ℝ) = η ^ (3 : ℕ) := Real.rpow_natCast η 3
    simpa only [hr, div_one] using one_div_le_one_div_of_le zero_lt_one h1
  · simpa using one_div_le_one_div_of_le zero_lt_one h2

/-- The N-dependent part of the top-moment coefficient decays uniformly over
the mesoscopic η-range whenever `ε < 1/3`. -/
theorem mesoscopic_top_coefficient_le {N η ε : ℝ}
    (hN : 0 < N) (hη : N ^ (-(2 / 3 : ℝ)) ≤ η) :
    N ^ ε / (N * η) ≤ N ^ (ε - 1 / 3) := by
  have hηpos : 0 < η := (Real.rpow_pos_of_pos hN _).trans_le hη
  have hden : N ^ (1 / 3 : ℝ) ≤ N * η := by
    calc
      N ^ (1 / 3 : ℝ) = N * N ^ (-(2 / 3 : ℝ)) := by
        conv_rhs => lhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add hN]
        congr 1
        norm_num
      _ ≤ N * η := mul_le_mul_of_nonneg_left hη hN.le
  rw [Real.rpow_sub hN]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hN.le _) (Real.rpow_pos_of_pos hN _) hden

/-- Choose the fixed upper height small enough first. The coefficient of the
top moment in (3.60) is then at most one half for all sufficiently large N,
uniformly over every η in the allowed interval. -/
theorem eventually_mesoscopic_top_coefficient_le_half {C ε : ℝ}
    (hC : 0 ≤ C) (hε : ε < 1 / 3) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ η → η ≤ 1 / (4 * (C + 1)) →
      C * (η + (N : ℝ) ^ ε / ((N : ℝ) * η)) ≤ 1 / 2 := by
  have hc : 0 < 1 / 3 - ε := by linarith
  have hz : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (ε - 1 / 3)) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop hc).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)).const_mul C
    simpa only [show ε - 1 / 3 = -(1 / 3 - ε) by ring, mul_zero] using ht
  have hsmall := hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop 1] with N hsmallN hN
  intro η hηlow hηhigh
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hηpos : 0 < η := (Real.rpow_pos_of_pos hNpos _).trans_le hηlow
  have hfixed : C * η ≤ 1 / 4 := by
    have hden : 0 < 4 * (C + 1) := by positivity
    have := (le_div_iff₀ hden).mp hηhigh
    nlinarith
  have hvariable := mul_le_mul_of_nonneg_left (mesoscopic_top_coefficient_le (ε := ε) hNpos hηlow) hC
  nlinarith

/-- Equation (3.60) implies `Z ≺ 1`, including the choice of the small fixed
upper height, both mesoscopic denominator estimates, the vanishing remainder,
Young absorption, and Markov's inequality. The cumulant estimate (3.60) itself
is the explicit hypothesis `hm`; no bounded moments are assumed. -/
theorem stochasticallyDominated_of_cumulant_moment_inequality
    (Z : ℕ → Ω → ℝ) (η : ℕ → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hZ : ∀ N ω, 1 ≤ Z N ω)
    (hη : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ η N ∧
      η N ≤ 1 / (4 * (C₀ + 1)))
    (hI : ∀ N q : ℕ, 0 < q →
      Integrable (fun ω => Z N ω ^ (2 * q)) μ ∧
      Integrable (fun ω => Z N ω ^ (((2 * q : ℕ) : ℝ) - 1)) μ ∧
      Integrable (fun ω => Z N ω ^ (((2 * q : ℕ) : ℝ) - 1 / 2)) μ)
    (hm : ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ε < 1 / 3 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ N in atTop,
          (∫ ω, Z N ω ^ (2 * q) ∂μ) ≤
            C₀ * (η N + (N : ℝ) ^ ε / ((N : ℝ) * η N)) *
              (∫ ω, Z N ω ^ (2 * q) ∂μ) +
            (C * (N : ℝ) ^ (3 * ε) * (1 + 1 / ((N : ℝ) ^ 2 * η N ^ 3))) *
              (∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1) ∂μ) +
            (C * (N : ℝ) ^ ε * (1 / ((N : ℝ) * η N ^ (3 / 2 : ℝ)))) *
              (∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1 / 2) ∂μ) + r N) :
    StochasticallyDominated μ Z (fun _ => 1) := by
  apply stochasticallyDominated_of_high_moment_inequality Z hZ hI
  intro q hq ε hε
  let δ : ℝ := min (ε / 3) (1 / 6)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ3 : δ < 1 / 3 := (min_le_right _ _).trans_lt (by norm_num)
  have h3δε : 3 * δ ≤ ε := by have := min_le_left (ε / 3) (1 / 6); dsimp [δ]; linarith
  have hδε : δ ≤ ε := by linarith
  obtain ⟨C, hC, r, hr, hmoment⟩ := hm q hq δ hδ hδ3
  refine ⟨2 * C, by positivity, ?_⟩
  have hsmall := eventually_mesoscopic_top_coefficient_le_half hC₀ hδ3
  have hrsmall := hr.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hmoment, hη, hsmall, hrsmall, eventually_ge_atTop 1]
    with N hmN hηN hsmallN hrN hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hα := hsmallN (η N) hηN.1 hηN.2
  obtain ⟨hden1, hden2⟩ := mesoscopic_inverse_coefficients hNpos hηN.1
  have hZpos : ∀ ω, 0 ≤ Z N ω := fun ω => zero_le_one.trans (hZ N ω)
  have hM : 0 ≤ ∫ ω, Z N ω ^ (2 * q) ∂μ := integral_nonneg (fun ω => pow_nonneg (hZpos ω) _)
  have hL : 0 ≤ ∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1) ∂μ :=
    integral_nonneg (fun ω => Real.rpow_nonneg (hZpos ω) _)
  have hH : 0 ≤ ∫ ω, Z N ω ^ (((2 * q : ℕ) : ℝ) - 1 / 2) ∂μ :=
    integral_nonneg (fun ω => Real.rpow_nonneg (hZpos ω) _)
  have hB : C * (N : ℝ) ^ (3 * δ) * (1 + 1 / ((N : ℝ) ^ 2 * η N ^ 3)) ≤
      (2 * C) * (N : ℝ) ^ ε := by
    calc
      _ ≤ C * (N : ℝ) ^ (3 * δ) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC (Real.rpow_nonneg hNpos.le _))
      _ ≤ C * (N : ℝ) ^ ε * 2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 h3δε) hC
      _ = _ := by ring
  have hC' : C * (N : ℝ) ^ δ * (1 / ((N : ℝ) * η N ^ (3 / 2 : ℝ))) ≤
      (2 * C) * (N : ℝ) ^ ε := by
    calc
      _ ≤ C * (N : ℝ) ^ δ * 1 :=
        mul_le_mul_of_nonneg_left hden2 (mul_nonneg hC (Real.rpow_nonneg hNpos.le _))
      _ ≤ C * (N : ℝ) ^ ε := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hδε) hC
      _ ≤ (2 * C) * (N : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
        linarith
  have htop := mul_le_mul_of_nonneg_right hα hM
  have hlow := mul_le_mul_of_nonneg_right hB hL
  have hhalf := mul_le_mul_of_nonneg_right hC' hH
  nlinarith

end PolynomialWigner
