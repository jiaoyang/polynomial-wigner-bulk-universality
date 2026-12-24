import PolynomialWigner.LoopEquations
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Polynomial-exponential separation used to exclude growing CMS branches.
The asymptotic coefficient is proved to vanish, rather than postulated. -/
noncomputable section
open scoped BigOperators Topology
open Filter Asymptotics
namespace PolynomialWigner

theorem polynomial_eq_zero_of_tendsto_real_eval_zero (P : Polynomial ℂ)
    (h : Tendsto (fun r : ℝ => P.eval (r:ℂ)) atTop (𝓝 0)) : P=0 := by
  have hd : P.degree≤0 := by
    by_contra hn
    have hi := P.tendsto_norm_atTop (lt_of_not_ge hn)
      (show Tendsto (fun r : ℝ => ‖(r:ℂ)‖) atTop atTop by
        simpa only [Complex.norm_real] using tendsto_norm_atTop_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop hi 0 (by simpa using h.norm)
  have hc := Polynomial.eq_C_of_degree_le_zero hd
  rw [hc] at h ⊢
  simp only [Polynomial.eval_C] at h
  have hz : P.coeff 0=0 := tendsto_nhds_unique tendsto_const_nhds h
  simp [hz]

theorem tendsto_exp_neg_mul_polynomial (P : Polynomial ℂ) {b : ℝ} (hb : 0<b) :
    Tendsto (fun r : ℝ => (Real.exp (-b*r):ℂ)*P.eval (r:ℂ)) atTop (𝓝 0) := by
  have hterm (k : ℕ) : Tendsto (fun r : ℝ =>
      (Real.exp (-b*r):ℂ)*(P.coeff k*(r:ℂ)^k)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb
    simp only [Real.rpow_natCast] at h
    have ht := ((Complex.continuous_ofReal.tendsto 0).comp h).const_mul (P.coeff k)
    convert ht using 1
    · funext r
      simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    · simp
  have hs := tendsto_finset_sum (Finset.range (P.natDegree+1)) (fun k _ => hterm k)
  simpa only [Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.sum_const_zero] using hs

/-- Once the whole observable is smaller than the growing exponential,
its polynomial coefficient vanishes.  The decaying branch is handled by
the proved exponential domination of every polynomial. -/
theorem growing_polynomial_coefficient_eq_zero (P Q : Polynomial ℂ)
    (F : ℝ → ℂ) (heq : ∀ᶠ r in atTop,
      F r=(Real.exp r:ℂ)*P.eval (r:ℂ)+(Real.exp (-r):ℂ)*Q.eval (r:ℂ))
    (hF : Tendsto (fun r => (Real.exp (-r):ℂ)*F r) atTop (𝓝 0)) : P=0 := by
  apply polynomial_eq_zero_of_tendsto_real_eval_zero
  have hQ := tendsto_exp_neg_mul_polynomial Q (by norm_num : (0:ℝ)<2)
  have hs := hF.sub hQ
  simp only [sub_zero] at hs
  apply hs.congr'
  filter_upwards [heq] with r hr
  rw [hr,mul_add,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,
    Real.exp_zero,Complex.ofReal_one,one_mul]
  have he : (Real.exp (-r):ℂ)*(Real.exp (-r):ℂ)=(Real.exp (-2*r):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  rw [← mul_assoc,he]
  ring

/-- A logarithmic quadratic is smaller than every positive linear rate. -/
theorem isLittleO_quadratic_log (A B C : ℝ) :
    (fun r : ℝ => C*(A*Real.log r+B)^2) =o[atTop] (fun r => r) := by
  have h2 : (fun r : ℝ => (Real.log r)^2) =o[atTop] (fun r => r) := by
    simpa only [Real.rpow_two,Real.rpow_one] using
      isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)
  have h1 : (fun r : ℝ => Real.log r) =o[atTop] (fun r => r) := by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)
  have h0 : (fun _r : ℝ => (1:ℝ)) =o[atTop] (fun r => r) := by
    simpa only [id_eq] using isLittleO_const_id_atTop (1:ℝ)
  have h := ((h2.const_mul_left (C*A^2)).add (h1.const_mul_left (2*C*A*B))).add
    (h0.const_mul_left (C*B^2))
  apply h.congr_left
  intro r
  ring

/-- Sublinear corrections to an exponentially decaying rate cannot prevent
that exponential from dominating an arbitrary complex polynomial. -/
theorem tendsto_exp_neg_add_mul_polynomial (P : Polynomial ℂ) {b : ℝ} (hb : 0<b)
    {g : ℝ → ℝ} (hg : g =o[atTop] (fun r => r)) :
    Tendsto (fun r : ℝ => (Real.exp (-b*r+g r):ℂ)*P.eval (r:ℂ)) atTop (𝓝 0) := by
  have hhalf : 0<b/2 := half_pos hb
  have hbase := (tendsto_exp_neg_mul_polynomial P hhalf).norm
  have hevent := hg.bound hhalf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (show Tendsto (fun r : ℝ => Real.exp (-(b/2)*r)*‖P.eval (r:ℂ)‖) atTop (𝓝 0) by
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_zero] using hbase)
  filter_upwards [hevent,eventually_ge_atTop (0:ℝ)] with r hr hr0
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr0] at hr
  have := le_abs_self (g r)
  linarith

/-- A concrete polynomial prefactor and a sublinear error in the exponent
suffice to eliminate the growing coefficient. -/
theorem growing_polynomial_coefficient_eq_zero_of_growth
    (P Q W : Polynomial ℂ) (F : ℝ → ℂ) (K : ℝ) {g : ℝ → ℝ}
    (hg : g =o[atTop] (fun r => r))
    (heq : ∀ᶠ r in atTop,
      F r=(Real.exp r:ℂ)*P.eval (r:ℂ)+(Real.exp (-r):ℂ)*Q.eval (r:ℂ))
    (hbound : ∀ᶠ r in atTop, ‖F r‖≤K*Real.exp (-r+g r)*‖W.eval (r:ℂ)‖) : P=0 := by
  apply growing_polynomial_coefficient_eq_zero P Q F heq
  have ht := (tendsto_exp_neg_add_mul_polynomial W (by norm_num : (0:ℝ)<2) hg).norm.const_mul K
  have ht' : Tendsto (fun r : ℝ => K*Real.exp (-2*r+g r)*‖W.eval (r:ℂ)‖) atTop (𝓝 0) := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_zero,mul_zero,mul_assoc] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ ht'
  filter_upwards [hbound] with r hr
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-r)*(K*Real.exp (-r+g r)*‖W.eval (r:ℂ)‖) :=
      mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    _ = _ := by
      have he : Real.exp (-r)*Real.exp (-r+g r)=Real.exp (-2*r+g r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = K*(Real.exp (-r)*Real.exp (-r+g r))*‖W.eval (r:ℂ)‖ := by ring
        _ = _ := by rw [he]

end PolynomialWigner
