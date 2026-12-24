import PolynomialWigner.AveragedEntryRemainder

/-!
# Exceptional-event and large-entry contributions

High entry moments control weighted tails, not only their probabilities.
Cauchy--Schwarz removes arbitrary exceptional matrix configurations using
polynomial second moments. All restrictions occur after differentiation.
-/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- On a large-entry event, additional moments buy arbitrary inverse powers
of the threshold. The lower moment may itself be the Taylor remainder weight. -/
theorem setIntegral_pow_le_higher_moment {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : ∀ ω, 0 ≤ Z ω)
    (q p : ℕ) (t : ℝ) (ht : 0 < t)
    (hi : Integrable (fun ω => Z ω ^ (q+p)) μ) :
    (∫ ω in {ω | t < Z ω}, Z ω ^ q ∂μ) ≤
      (∫ ω, Z ω ^ (q+p) ∂μ) / t ^ p := by
  have htpos : 0 < t ^ p := pow_pos ht p
  calc
    (∫ ω in {ω | t < Z ω}, Z ω ^ q ∂μ) ≤
        ∫ ω in {ω | t < Z ω}, Z ω ^ (q+p) / t ^ p ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun ω => pow_nonneg (hZ ω) _))
        ((hi.div_const _).restrict)
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const hZm)] with ω hω
      apply (le_div_iff₀ htpos).mpr
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hω.le _) (pow_nonneg (hZ ω) _)
    _ ≤ ∫ ω, Z ω ^ (q+p) / t ^ p ∂μ :=
      integral_mono_measure μ.restrict_le_self
        (ae_of_all _ (fun ω => div_nonneg (pow_nonneg (hZ ω) _) htpos.le)) (hi.div_const _)
    _ = _ := integral_div _ _

/-- A high-probability estimate with a polynomial second moment gives a
quantitative expectation estimate on any measurable good event. -/
theorem norm_integral_le_good_bound_add_sqrt_tail [IsProbabilityMeasure μ]
    {F : Ω → ℂ} (hF : Measurable F) (h₂ : Integrable (fun ω => ‖F ω‖ ^ 2) μ)
    (G : Set Ω) {T M δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hgood : ∀ ω ∈ G, ‖F ω‖ ≤ T)
    (hsecond : (∫ ω, ‖F ω‖ ^ 2 ∂μ) ≤ M)
    (hbad : μ Gᶜ ≤ ENNReal.ofReal δ) :
    ‖∫ ω, F ω ∂μ‖ ≤ T + Real.sqrt M * Real.sqrt δ := by
  apply (norm_integral_le_integral_norm _).trans
  have htail : μ {ω | T < |‖F ω‖|} ≤ ENNReal.ofReal δ := by
    apply (measure_mono ?_).trans hbad
    intro ω hω hmem
    have hg := hgood ω hmem
    simp only [Set.mem_setOf_eq, abs_of_nonneg (norm_nonneg _)] at hω
    exact (not_lt_of_ge hg) hω
  simpa only [abs_of_nonneg (norm_nonneg _)] using
    integral_abs_le_threshold_add_sqrt_tail hF.norm h₂ hT hδ hsecond htail

namespace WignerInput
variable {k : ℕ} {β : Beta} (W : WignerInput k β Ω μ)

/-- Arbitrarily high Wigner moments control every weighted large-entry tail,
with the correct entry scaling retained in the lower power. -/
theorem entry_weighted_large_tail (N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N)
    (q p : ℕ) (T : ℝ) (hT : 0 < T) :
    (∫ ω in {ω | (Real.sqrt N)⁻¹ * T < ‖W.X N r ω i j‖},
      ‖W.X N r ω i j‖ ^ q ∂μ) ≤
        (Real.sqrt N)⁻¹ ^ q * W.entryMomentConstant (q+p) / T ^ p := by
  have hs : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  apply (setIntegral_pow_le_higher_moment (W.measurable_entry N r i j).norm
    (fun _ => norm_nonneg _) q p ((Real.sqrt N)⁻¹*T) (mul_pos hs hT)
    (W.moment_integrable N r i j (q+p))).trans
  calc
    (∫ ω, ‖W.X N r ω i j‖ ^ (q+p) ∂μ) / ((Real.sqrt N)⁻¹*T)^p ≤
        ((Real.sqrt N)⁻¹^(q+p)*W.entryMomentConstant (q+p)) /
          ((Real.sqrt N)⁻¹*T)^p :=
      div_le_div_of_nonneg_right (W.scaled_entry_moment_le (q+p) N hN r i j) (by positivity)
    _ = _ := by rw [pow_add,mul_pow]; field_simp; ring

/-- The unweighted large-entry probability bound is a direct consequence of
Wigner's high moments, without an additional tail assumption. -/
theorem entry_large_probability [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N)
    (p : ℕ) (T : ℝ) (hT : 0 < T) :
    μ {ω | (Real.sqrt N)⁻¹ * T < ‖W.X N r ω i j‖} ≤
      ENNReal.ofReal (W.entryMomentConstant p / T ^ p) := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg (W.entryMomentConstant_nonneg p) (by positivity))]
  simpa only [pow_zero, integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ, one_mul, Nat.zero_add] using
      W.entry_weighted_large_tail N hN r i j 0 p T hT

end WignerInput

/-- Polynomial second moments make the contribution of an overwhelming
exceptional event smaller than any prescribed inverse power. -/
theorem exceptional_setIntegral_arbitrarily_small [IsProbabilityMeasure μ]
    (F : ℕ → Ω → ℂ) (G : ℕ → Set Ω) (a D : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hm : ∀ᶠ N in atTop, Measurable (F N) ∧
      Integrable (fun ω => ‖F N ω‖ ^ 2) μ ∧
      (∫ ω, ‖F N ω‖ ^ 2 ∂μ) ≤ A * (N : ℝ) ^ (2*a))
    (hbad : ∀ p : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^p)⁻¹)) :
    ∀ᶠ N in atTop, (∫ ω in (G N)ᶜ, ‖F N ω‖ ∂μ) ≤ ((N : ℝ)^D)⁻¹ := by
  have hlarge : ∀ᶠ N : ℕ in atTop, Real.sqrt A ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (Real.sqrt A))
  filter_upwards [hm,hbad (2*(a+D+1)),hlarge,eventually_ge_atTop 1] with N hmN hb hlarge hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprob : μ.real (G N)ᶜ ≤ ((N : ℝ)^(2*(a+D+1)))⁻¹ := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity :
      0 ≤ ((N : ℝ)^(2*(a+D+1)))⁻¹)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hcs := setIntegral_abs_le_sqrt_second_moment hmN.1.norm hmN.2.1 ((G N)ᶜ)
  simp only [abs_of_nonneg (norm_nonneg _)] at hcs
  apply hcs.trans
  calc
    Real.sqrt (∫ ω, ‖F N ω‖ ^ 2 ∂μ) * Real.sqrt (μ.real (G N)ᶜ) ≤
        Real.sqrt (A*(N : ℝ)^(2*a)) * Real.sqrt (((N : ℝ)^(2*(a+D+1)))⁻¹) :=
      mul_le_mul (Real.sqrt_le_sqrt hmN.2.2) (Real.sqrt_le_sqrt hprob)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt A * ((N : ℝ)^(D+1))⁻¹ := by
      rw [Real.sqrt_mul hA, show 2*a=a*2 by omega, pow_mul,
        Real.sqrt_sq (by positivity), show 2*(a+D+1)=(a+D+1)*2 by omega, pow_mul,
        ← inv_pow, Real.sqrt_sq (by positivity)]
      rw [show a+D+1=a+(D+1) by omega, pow_add]
      field_simp; ring
    _ ≤ (N : ℝ) * ((N : ℝ)^(D+1))⁻¹ :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [pow_succ]; field_simp; ring

end PolynomialWigner
