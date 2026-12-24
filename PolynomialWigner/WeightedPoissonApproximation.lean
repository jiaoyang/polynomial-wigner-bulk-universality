import PolynomialWigner.WeightedJointCountingMeasure

/-! Poisson inversion remains valid for the actual locally finite counting
measures because compact Poisson convolutions have the Nevanlinna weight as a
uniform integrable envelope. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

lemma poissonKernel_div_weight_le {c : ℝ} (hc : 0<c) (x t : ℝ) :
    poissonKernel c (t-x)/nevanlinnaWeight t ≤
      (1+2*x^2)*poissonKernel c (t-x)+2/(Real.pi*c) := by
  have hp : Real.pi≠0 := Real.pi_ne_zero
  have hd : 1+(c*(t-x))^2≠0 := by positivity
  have ht : 1+t^2≠0 := by positivity
  have he : (1+2*x^2)*poissonKernel c (t-x)+2/(Real.pi*c)-
      poissonKernel c (t-x)/nevanlinnaWeight t =
      (2+(c*(t-2*x))^2)/(Real.pi*c*(1+(c*(t-x))^2)) := by
    dsimp [poissonKernel,cauchyDensity,nevanlinnaWeight]
    field_simp
    <;> ring
  have hn : 0≤(2+(c*(t-2*x))^2)/(Real.pi*c*(1+(c*(t-x))^2)) := by positivity
  linarith

/-- A fixed compact test has a uniform weighted convolution bound at every
small Poisson height. -/
theorem exists_weighted_poisson_convolution_bound (f : ℝ →C_c ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀c : ℝ,1≤c → ∀t : ℝ,
      ‖∫x,poissonKernel c (t-x)*f x‖/nevanlinnaWeight t ≤ C := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 : 0≤M := (norm_nonneg (f 0)).trans (hM 0)
  let C := (1+2*R^2)*M+2/Real.pi*(∫x,‖f x‖)
  have hfi : Integrable (fun x : ℝ => ‖f x‖) :=
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c hc t
  have hc0 : 0<c := lt_of_lt_of_le zero_lt_one hc
  have hw0 : 0<nevanlinnaWeight t := by dsimp [nevanlinnaWeight]; positivity
  have hk : Integrable (fun x => poissonKernel c (t-x)) := by
    simpa only [sub_eq_add_neg] using ((integrable_poissonKernel hc0.ne').comp_add_left t).comp_neg
  have hpi := (integrable_poissonKernel_mul f hc0 t).norm.div_const (nevanlinnaWeight t)
  have hi : Integrable (fun x : ℝ => ((1+2*R^2)*M)*poissonKernel c (t-x)+
      (2/Real.pi)*‖f x‖) := (hk.const_mul _).add (hfi.const_mul _)
  calc
    _ ≤ (∫x,‖poissonKernel c (t-x)*f x‖)/nevanlinnaWeight t :=
      div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hw0.le
    _ = ∫x,‖poissonKernel c (t-x)*f x‖/nevanlinnaWeight t := (integral_div _ _).symm
    _ ≤ ∫x,((1+2*R^2)*M)*poissonKernel c (t-x)+(2/Real.pi)*‖f x‖ := by
      apply integral_mono hpi hi
      intro x
      dsimp only
      by_cases hx : f x=0
      · simp only [hx,mul_zero,norm_zero,zero_div,mul_zero,add_zero]
        exact mul_nonneg (mul_nonneg (by positivity) hM0) (poissonKernel_nonneg hc0.le _)
      · have hxR : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
        have hx2 : x^2≤R^2 := by nlinarith [(abs_le.mp hxR).1,(abs_le.mp hxR).2]
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (poissonKernel_nonneg hc0.le _),
          show poissonKernel c (t-x)*‖f x‖/nevanlinnaWeight t =
            (poissonKernel c (t-x)/nevanlinnaWeight t)*‖f x‖ by ring]
        calc
          _ ≤ ((1+2*x^2)*poissonKernel c (t-x)+2/(Real.pi*c))*‖f x‖ :=
            mul_le_mul_of_nonneg_right (poissonKernel_div_weight_le hc0 x t) (norm_nonneg _)
          _ ≤ ((1+2*R^2)*M)*poissonKernel c (t-x)+(2/Real.pi)*‖f x‖ := by
            have hdiv : 2/(Real.pi*c)≤2/Real.pi := by
              apply div_le_div_of_nonneg_left (by norm_num) Real.pi_pos
              nlinarith [Real.pi_pos]
            nlinarith [poissonKernel_nonneg hc0.le (t-x),norm_nonneg (f x),hM x,
              mul_le_mul_of_nonneg_right hx2 (poissonKernel_nonneg hc0.le (t-x)),
              mul_le_mul_of_nonneg_right hdiv (norm_nonneg (f x)),
              mul_le_mul_of_nonneg_left (hM x)
                (mul_nonneg (by positivity : 0≤1+2*R^2) (poissonKernel_nonneg hc0.le (t-x)))]
    _ = C := by
      rw [integral_add (hk.const_mul _) (hfi.const_mul _),integral_const_mul,
        integral_const_mul,integral_poissonKernel_sub hc0,mul_one]

end PolynomialWigner
