import PolynomialWigner.PoissonApproximation
import PolynomialWigner.StieltjesAtoms
import PolynomialWigner.LocalMeasureDetermination

/-! # Local Stieltjes inversion at continuous upper boundary values

Poisson regularization and dominated convergence identify the actual spectral
measure with its boundary imaginary part divided by π.
-/
noncomputable section
open scoped Topology ENNReal CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

theorem poissonKernel_eq_resolvent_im {c : ℝ} (hc : 0 < c) (x t : ℝ) :
    poissonKernel c (t-x) =
      ((c⁻¹) / Complex.normSq ((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))) / Real.pi := by
  have hd : 1+(c*(t-x))^2 ≠ 0 := by positivity
  have hd' : (t-x)^2+c⁻¹^2 ≠ 0 := by positivity
  have hn : Complex.normSq ((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I)) = (t-x)^2+c⁻¹^2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.add_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_sub]
    ring
  rw [hn, eq_div_iff Real.pi_ne_zero, eq_div_iff hd']
  dsimp [poissonKernel, cauchyDensity]
  field_simp [hc.ne', Real.pi_ne_zero, hd]
  ring

theorem poissonKernel_integral_eq_stieltjes_im (μ : Measure ℝ) [IsFiniteMeasure μ]
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (∫ t, poissonKernel c (t-x) ∂μ) =
      (∫ t, ((t:ℂ)-((x:ℂ)+(c⁻¹:ℝ)*Complex.I))⁻¹ ∂μ).im / Real.pi := by
  rw [finite_stieltjes_im μ (by simpa using (inv_pos.mpr hc).ne'), ← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
      using poissonKernel_eq_resolvent_im hc x t

theorem complex_mem_closedBall_of_real_mem {E R x y : ℝ}
    (hx : x ∈ Metric.ball E (R/2)) (hy : |y| ≤ R/2) :
    (x:ℂ)+(y:ℂ)*Complex.I ∈ Metric.closedBall (E:ℂ) R := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  calc
    ‖(x:ℂ)+(y:ℂ)*Complex.I-(E:ℂ)‖ = ‖((x-E:ℝ):ℂ)+(y:ℂ)*Complex.I‖ := by congr 1; push_cast; ring
    _ ≤ ‖((x-E:ℝ):ℂ)‖ + ‖(y:ℂ)*Complex.I‖ := norm_add_le _ _
    _ = |x-E|+|y| := by simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    _ ≤ R := by
      have hx' : |x-E| < R/2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
      linarith

/-- Continuous upper boundary values give the exact compact-test inversion
identity on an interior real interval. -/
theorem stieltjes_boundary_integral_compact_test (μ : Measure ℝ) [IsFiniteMeasure μ]
    {E R : ℝ} (hR : 0 < R) (F : ℂ → ℂ)
    (hF : ContinuousOn F (Metric.closedBall (E:ℂ) R))
    (hagree : ∀ z ∈ Metric.closedBall (E:ℂ) R, 0 < z.im →
      (∫ t, ((t:ℂ)-z)⁻¹ ∂μ) = F z)
    (f : ℝ →C_c ℝ) (hf : tsupport f ⊆ Metric.ball E (R/2)) :
    (∫ t, f t ∂μ) = ∫ x, f x * (F x).im / Real.pi := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (E:ℂ) R).exists_bound_of_continuousOn hF
  have hη : ∀ᶠ n : ℕ in atTop, |atomRecoveryHeight n| ≤ R/2 := by
    filter_upwards [tendsto_atomRecoveryHeight.eventually (gt_mem_nhds (half_pos hR))] with n hn
    simpa only [abs_of_pos (atomRecoveryHeight_pos n)] using hn.le
  have heq (n : ℕ) (x : ℝ) (hx : x ∈ tsupport f)
      (hn : |atomRecoveryHeight n| ≤ R/2) :
      (∫ t, poissonKernel ((n:ℝ)+1) (t-x) ∂μ) =
        (F ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I)).im / Real.pi := by
    rw [poissonKernel_integral_eq_stieltjes_im μ (by positivity)]
    have hh := hagree _ (complex_mem_closedBall_of_real_mem (hf hx) hn)
      (by simpa using atomRecoveryHeight_pos n)
    simpa only [atomRecoveryHeight, one_div] using congrArg (fun z:ℂ => z.im/Real.pi) hh
  have hl := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := atTop)
    (F := fun n : ℕ => fun x : ℝ => f x * (∫ t, poissonKernel ((n:ℝ)+1) (t-x) ∂μ))
    (f := fun x : ℝ => f x * (F x).im / Real.pi)
    (fun x => ‖f x‖ * (C / Real.pi)) ?_ ?_
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const _) ?_
  · exact tendsto_nhds_unique (tendsto_poissonKernel_measure_pairing μ f) hl
  · exact Filter.Eventually.of_forall fun n => by
      have hi := (integrable_poissonKernel_pairing μ f (show 0 < (n:ℝ)+1 by positivity)).integral_prod_left
      simpa only [integral_mul_const, mul_comm] using hi.aestronglyMeasurable
  · filter_upwards [hη] with n hn
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport f
    · rw [heq n x hx hn, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact div_le_div_of_nonneg_right
        ((Complex.abs_im_le_norm _).trans (hC _ (complex_mem_closedBall_of_real_mem (hf hx) hn))) Real.pi_pos.le
    · have hz : f x = 0 := Classical.byContradiction (fun hfx => hx (subset_tsupport f hfx))
      simp [hz]
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport f
    · have hx' : dist (x:ℂ) (E:ℂ) < R := by
        have hh : |x-E| < R/2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hf hx
        simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hh.trans (half_lt_self hR)
      have hc : ContinuousAt F (x:ℂ) := (hF _ (le_of_lt hx')).continuousAt
        (Metric.closedBall_mem_nhds_of_mem (show (x:ℂ) ∈ Metric.ball (E:ℂ) R from hx'))
      have ht : Tendsto (fun n => (x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) atTop (𝓝 (x:ℂ)) := by
        simpa using tendsto_const_nhds.add (tendsto_atomRecoveryHeight.ofReal.mul_const Complex.I)
      have h := (((Complex.continuous_im.tendsto _).comp (hc.tendsto.comp ht)).div_const Real.pi).const_mul (f x)
      simp only [← mul_div_assoc] at h
      apply h.congr'
      filter_upwards [hη] with n hn
      simpa only [Function.comp_apply, ← mul_div_assoc] using
        congrArg (fun y : ℝ => f x*y) (heq n x hx hn).symm
    · have hz : f x = 0 := Classical.byContradiction (fun hfx => hx (subset_tsupport f hfx))
      simp only [hz, zero_mul, zero_div]
      exact tendsto_const_nhds

/-- A continuous upper Stieltjes boundary has nonnegative imaginary part. -/
theorem stieltjes_boundary_im_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {E R x : ℝ} (hR : 0 < R) (F : ℂ → ℂ)
    (hF : ContinuousOn F (Metric.closedBall (E:ℂ) R))
    (hagree : ∀ z ∈ Metric.closedBall (E:ℂ) R, 0 < z.im →
      (∫ t, ((t:ℂ)-z)⁻¹ ∂μ) = F z)
    (hx : x ∈ Metric.ball E (R/2)) : 0 ≤ (F x).im := by
  have hx' : dist (x:ℂ) (E:ℂ) < R := by
    have hh : |x-E| < R/2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using hh.trans (half_lt_self hR)
  have hc : ContinuousAt F (x:ℂ) := (hF _ hx'.le).continuousAt
    (Metric.closedBall_mem_nhds_of_mem hx')
  have ht : Tendsto (fun n => (x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) atTop (𝓝 (x:ℂ)) := by
    simpa using tendsto_const_nhds.add (tendsto_atomRecoveryHeight.ofReal.mul_const Complex.I)
  apply ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hc.tendsto.comp ht))
  filter_upwards [tendsto_atomRecoveryHeight.eventually (gt_mem_nhds (half_pos hR))] with n hn
  have hz : 0 < ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I).im := by simpa using atomRecoveryHeight_pos n
  dsimp only [Function.comp_apply]
  rw [← hagree _ (complex_mem_closedBall_of_real_mem hx
    (by simpa only [abs_of_pos (atomRecoveryHeight_pos n)] using hn.le)) hz,
    finite_stieltjes_im μ hz.ne']
  exact integral_nonneg (fun _ => div_nonneg hz.le (Complex.normSq_nonneg _))

/-- Stieltjes inversion as equality of actual restricted measures. A measurable
candidate agreeing with the continuous boundary is the local density. -/
theorem stieltjes_boundary_restrict_eq_withDensity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {E R : ℝ} (hR : 0 < R) (F : ℂ → ℂ)
    (hF : ContinuousOn F (Metric.closedBall (E:ℂ) R))
    (hagree : ∀ z ∈ Metric.closedBall (E:ℂ) R, 0 < z.im →
      (∫ t, ((t:ℂ)-z)⁻¹ ∂μ) = F z)
    (ρ : ℝ → ℝ) (hρ : Measurable ρ)
    (hρeq : ∀ x ∈ Metric.ball E (R/2), ρ x = (F x).im / Real.pi) :
    μ.restrict (Metric.ball E (R/2)) =
      (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (Metric.ball E (R/2)) := by
  let U := Metric.ball E (R/2)
  have hU : IsOpen U := Metric.isOpen_ball
  have hρ0 (x : ℝ) (hx : x ∈ U) : 0 ≤ ρ x := by
    rw [hρeq x hx]
    exact div_nonneg (stieltjes_boundary_im_nonneg μ hR F hF hagree hx) Real.pi_pos.le
  obtain ⟨C, hC⟩ := (isCompact_closedBall (E:ℂ) R).exists_bound_of_continuousOn hF
  have hb (x : ℝ) (hx : x ∈ U) : ‖ρ x‖ ≤ C/Real.pi := by
    rw [hρeq x hx, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply (Complex.abs_im_le_norm _).trans
    apply hC
    simpa using complex_mem_closedBall_of_real_mem hx (show |(0:ℝ)| ≤ R/2 by simpa only [abs_zero] using (half_pos hR).le)
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hi : Integrable ρ (volume.restrict U) := by
    apply (integrable_const (C/Real.pi)).mono' hρ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using hb x hx
  let ν := (volume.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x))
  haveI : IsFiniteMeasure ν :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      hρ.aestronglyMeasurable (by filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using hρ0 x hx)).mpr hi)
  have he : μ.restrict U = ν.restrict U := by
    apply restrict_eq_of_local_test_integrals μ ν hU
    intro f hf
    rw [stieltjes_boundary_integral_compact_test μ hR F hF hagree f hf]
    rw [show ν = (volume.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    calc
      (∫ x, f x * (F x).im / Real.pi) = ∫ x, f x * ρ x := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x
        dsimp only
        by_cases hx : x ∈ U
        · rw [hρeq x hx, mul_div_assoc]
        · have hz : f x = 0 := Classical.byContradiction (fun hfx => hx (hf (subset_tsupport f hfx)))
          simp [hz]
      _ = ∫ x in U, f x * ρ x := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hz : f x = 0 := Classical.byContradiction (fun hfx => hx (hf (subset_tsupport f hfx)))
        simp [hz]
      _ = ∫ x in U, (ENNReal.ofReal (ρ x)).toReal • f x := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        rw [ENNReal.toReal_ofReal (hρ0 x hx), smul_eq_mul, mul_comm]
  dsimp [ν] at he
  rw [← restrict_withDensity hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
    Set.inter_self] at he
  exact he

end PolynomialWigner
