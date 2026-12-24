import PolynomialWigner.PoissonSquareExpectation

/-! An almost-everywhere nonnegative limit has finite expectation bounded by
the limiting expectations. This is Fatou's lemma, with integrability derived
rather than assumed. -/
noncomputable section
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

theorem integrable_and_integral_le_of_nonnegative_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : ℕ→Ω→ℝ} {g : Ω→ℝ} {C : ℝ}
    (hi : ∀n,Integrable (F n) μ)
    (hn : ∀n,0 ≤ᵐ[μ] F n)
    (hl : ∀ᵐω∂μ,Tendsto (fun n=>F n ω) atTop (𝓝 (g ω)))
    (hm : Tendsto (fun n=>∫ω,F n ω ∂μ) atTop (𝓝 C)) :
    Integrable g μ ∧ (∫ω,g ω ∂μ) ≤ C := by
  have hgn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hl,ae_all_iff.mpr hn] with ω hω hnω
    exact ge_of_tendsto hω (Eventually.of_forall hnω)
  have hCn : 0≤C := ge_of_tendsto hm
    (Eventually.of_forall (fun n=>integral_nonneg_of_ae (hn n)))
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hi n).aestronglyMeasurable) hl
  have hlim : ∀ᵐω∂μ,Tendsto (fun n=>ENNReal.ofReal (F n ω)) atTop (𝓝 (ENNReal.ofReal (g ω))) :=
    hl.mono (fun _ h=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
  have hmean : Tendsto (fun n=>∫⁻ω,ENNReal.ofReal (F n ω) ∂μ) atTop (𝓝 (ENNReal.ofReal C)) := by
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
    convert hh using 1
    ext n
    exact (ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)).symm
  have hbound : (∫⁻ω,ENNReal.ofReal (g ω) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ω,liminf (fun n=>ENNReal.ofReal (F n ω)) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono (fun _ h=>h.liminf_eq.symm))
      _ ≤ liminf (fun n=>∫⁻ω,ENNReal.ofReal (F n ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n=>(hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = _ := hmean.liminf_eq
  have hgi : Integrable g μ := by
    refine ⟨hgm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he : (∫⁻ω,ENNReal.ofReal ‖g ω‖ ∂μ) = ∫⁻ω,ENNReal.ofReal (g ω) ∂μ :=
      lintegral_congr_ae (hgn.mono (fun _ h=>by dsimp only; rw [Real.norm_eq_abs,abs_of_nonneg h]))
    rw [he]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hgi hgn] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hCn).mp hbound

/-- A supplied deterministic recovery theorem is enough to bound its genuine
expectation; no dominating random variable or interchange of limits is needed. -/
theorem poisson_square_recovery_expectation_bound
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ→C_c ℝ) (hf : ∀x,0≤f x) (g : AnchoredCountingState→ℝ)
    (hrecovery : ∀ᵐs∂ν,Tendsto (fun n : ℕ=>atomRecoveryHeight n*(∫x,
      f x*(anchoredNevanlinna s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im^2))
        atTop (𝓝 (g s))) :
    Integrable g ν ∧ (∫s,g s ∂ν) ≤ (1/2)*(∫x,f x) := by
  apply integrable_and_integral_le_of_nonnegative_limit ν
    (fun n=>(expected_integrated_poisson_square ν hh ha he (atomRecoveryHeight_pos n) f).1)
    (fun n=>Eventually.of_forall (integrated_poisson_square_nonneg (atomRecoveryHeight_pos n).le f hf))
    hrecovery
    (tendsto_expected_integrated_poisson_square_recovery ν hh ha he f)

end PolynomialWigner
