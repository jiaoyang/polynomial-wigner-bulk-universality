import PolynomialWigner.FockBoundaryDensity

/-! Quantified neighborhoods for the physical boundary density.  The analytic
matrix germ yields one closed complex ball on which the scalar transform and
the canonical real density are identified simultaneously. -/
noncomputable section
open scoped Topology BigOperators ComplexOrder
open Filter MeasureTheory Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

theorem conditionR_exists_density_neighborhood {L : Pencil k d}
    (D : DysonData L) (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ R : ℝ, 0 < R ∧ ∃ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (Metric.closedBall (E : ℂ) R) ∧
      (∀ z ∈ Metric.closedBall (E : ℂ) R, 0 < z.im →
        F z = ∫ x, ((x : ℂ) - z)⁻¹ ∂μ) ∧
      ∀ x ∈ Metric.ball E (R / 2),
        stieltjesBoundaryDensity μ x = (F x).im / Real.pi := by
  obtain ⟨G, hG, hagree, _, _⟩ := conditionR_upper_analytic_continuation D E hR hHol
  have hre : Tendsto Complex.re (𝓝 (E : ℂ)) (𝓝 E) := by
    simpa using Complex.continuous_re.tendsto (E : ℂ)
  have heq := stieltjesBoundaryDensity_eventually_eq D μ hst hG hagree
  have hall : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), AnalyticAt ℂ G z ∧
      (0 < z.im → D.M z = G z) ∧
      stieltjesBoundaryDensity μ z.re = (G z.re 0 0).im / Real.pi := by
    filter_upwards [hG.eventually_analyticAt, hagree, hre.eventually heq] with z hz hz' hz''
    exact ⟨hz, hz', hz''⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε / 2, half_pos hε, fun z => G z 0 0, ?_, ?_, ?_⟩
  · intro z hz
    have hzε : dist z (E : ℂ) < ε := lt_of_le_of_lt hz (by linarith)
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hball hzε).1 0) 0
  · intro z hz him
    have hzε : dist z (E : ℂ) < ε := lt_of_le_of_lt hz (by linarith)
    change G z 0 0 = _
    rw [← (hball hzε).2.1 him]
    exact hst z him
  · intro x hx
    have hxε : dist (x : ℂ) (E : ℂ) < ε := by
      simp only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact lt_trans (show |x - E| < ε / 2 / 2 from hx) (by linarith)
    simpa using (hball hxε).2.2

end PolynomialWigner
