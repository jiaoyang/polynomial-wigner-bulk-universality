import PolynomialWigner.SquaredCauchyApproximation

/-! Scaled products of two Poisson kernels recover precisely the diagonal.
The estimate and limit apply before any assumption on atom multiplicities. -/
noncomputable section
open scoped Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1000000

def poissonPairIntegral (f : ℝ →C_c ℝ) (c a b : ℝ) : ℝ :=
  c⁻¹ * ∫x,poissonKernel c (a-x)*poissonKernel c (b-x)*f x

theorem integrable_poissonPair (f : ℝ →C_c ℝ) (c a b : ℝ) :
    Integrable (fun x=>poissonKernel c (a-x)*poissonKernel c (b-x)*f x) :=
  ((((continuous_poissonKernel c).comp (continuous_const.sub continuous_id)).mul
    ((continuous_poissonKernel c).comp (continuous_const.sub continuous_id))).mul
    f.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left

theorem scaled_poissonKernel_sq {c : ℝ} (hc : c≠0) (x : ℝ) :
    c⁻¹*(poissonKernel c x)^2=(2*Real.pi)⁻¹*squaredPoissonKernel c x := by
  unfold poissonKernel cauchyDensity squaredPoissonKernel squaredCauchyDensity
  field_simp
  <;> ring

theorem poissonPairIntegral_self (f : ℝ →C_c ℝ) {c : ℝ} (hc : c≠0) (a : ℝ) :
    poissonPairIntegral f c a a =
      (2*Real.pi)⁻¹*(∫x,squaredPoissonKernel c (a-x)*f x) := by
  unfold poissonPairIntegral
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by
    dsimp only
    rw [← mul_assoc,← sq,scaled_poissonKernel_sq hc,mul_assoc])

theorem tendsto_poissonPairIntegral_self (f : ℝ →C_c ℝ) (a : ℝ) :
    Tendsto (fun c:ℝ=>poissonPairIntegral f c a a) atTop (𝓝 ((2*Real.pi)⁻¹*f a)) := by
  apply ((tendsto_squaredPoissonKernel_integral f a).const_mul _).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact (poissonPairIntegral_self f hc.ne' a).symm

theorem poissonKernel_pair_offdiag_bound {c a b : ℝ} (hc : 0<c) (hab : a≠b) (x : ℝ) :
    poissonKernel c (a-x)*poissonKernel c (b-x) ≤
      (2/(Real.pi*c*(a-b)^2))*(poissonKernel c (a-x)+poissonKernel c (b-x)) := by
  have hd : 0<(a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have ha : 0<1+(c*(a-x))^2 := by positivity
  have hb : 0<1+(c*(b-x))^2 := by positivity
  unfold poissonKernel cauchyDensity
  have he : (2/(Real.pi*c*(a-b)^2))*(poissonKernel c (a-x)+poissonKernel c (b-x)) -
      poissonKernel c (a-x)*poissonKernel c (b-x) =
      (4+(c*(a+b-2*x))^2)/(Real.pi^2*(a-b)^2*(1+(c*(a-x))^2)*(1+(c*(b-x))^2)) := by
    unfold poissonKernel cauchyDensity
    field_simp
    <;> ring
  have hn : 0≤(4+(c*(a+b-2*x))^2)/(Real.pi^2*(a-b)^2*(1+(c*(a-x))^2)*(1+(c*(b-x))^2)) := by positivity
  unfold poissonKernel cauchyDensity at he
  linarith

theorem norm_poissonPairIntegral_offdiag_le (f : ℝ →C_c ℝ) {c C a b : ℝ}
    (hc : 0<c) (hC : ∀x,‖f x‖≤C) (hab : a≠b) :
    ‖poissonPairIntegral f c a b‖ ≤ c⁻¹*(4*C/(Real.pi*c*(a-b)^2)) := by
  have hka : Integrable (fun x=>poissonKernel c (a-x)) := by
    simpa only [sub_eq_add_neg] using ((integrable_poissonKernel hc.ne').comp_add_left a).comp_neg
  have hkb : Integrable (fun x=>poissonKernel c (b-x)) := by
    simpa only [sub_eq_add_neg] using ((integrable_poissonKernel hc.ne').comp_add_left b).comp_neg
  have hC0 : 0≤C := (norm_nonneg (f 0)).trans (hC 0)
  unfold poissonPairIntegral
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  calc
    _ ≤ ∫x,‖poissonKernel c (a-x)*poissonKernel c (b-x)*f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫x,(2/(Real.pi*c*(a-b)^2))*(poissonKernel c (a-x)+poissonKernel c (b-x))*C := by
      apply integral_mono (integrable_poissonPair f c a b).norm ((hka.add hkb).const_mul _ |>.mul_const C)
      intro x
      dsimp only
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
        (poissonKernel_nonneg hc.le _) (poissonKernel_nonneg hc.le _))]
      exact mul_le_mul (poissonKernel_pair_offdiag_bound hc hab x) (hC x) (norm_nonneg _)
        (mul_nonneg (by positivity) (add_nonneg (poissonKernel_nonneg hc.le _)
          (poissonKernel_nonneg hc.le _)))
    _ = _ := by
      rw [integral_mul_const,integral_const_mul,integral_add hka hkb,
        integral_poissonKernel_sub hc,integral_poissonKernel_sub hc]
      ring

theorem tendsto_poissonPairIntegral_offdiag (f : ℝ →C_c ℝ) {a b : ℝ} (hab : a≠b) :
    Tendsto (fun c:ℝ=>poissonPairIntegral f c a b) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun c:ℝ=>c⁻¹*(4*C/(Real.pi*c*(a-b)^2))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul
      (4*C/(Real.pi*(a-b)^2))
    convert h using 1
    · ext c
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp
  apply squeeze_zero' (Eventually.of_forall fun c=>norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  exact norm_poissonPairIntegral_offdiag_le f hc hC hab

theorem tendsto_poissonPairIntegral (f : ℝ →C_c ℝ) (a b : ℝ) :
    Tendsto (fun c:ℝ=>poissonPairIntegral f c a b) atTop
      (𝓝 (if a=b then (2*Real.pi)⁻¹*f a else 0)) := by
  by_cases h : a=b
  · subst b
    simpa using tendsto_poissonPairIntegral_self f a
  · simpa [h] using tendsto_poissonPairIntegral_offdiag f h

end PolynomialWigner
