import PolynomialWigner.GaussianCoordinates

/-! Dimension-uniform moments of actual finite Gaussian linear forms, derived
from independence and the exponential moment formula. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 300000
variable {ι : Type*}

def gaussianLinearForm (s : Finset ι) (c : ι→ℝ) (ω : GaussianSpace ι) : ℝ :=
  ∑i∈s,c i*ω i

theorem gaussianLinearForm_measurable (s : Finset ι) (c : ι→ℝ) :
    Measurable (gaussianLinearForm s c) := by
  unfold gaussianLinearForm
  fun_prop

theorem gaussianLinearForm_integrable_exp (s : Finset ι) (c : ι→ℝ) (t : ℝ) :
    Integrable (fun ω=>Real.exp (t*gaussianLinearForm s c ω)) (gaussianProduct ι) := by
  have hi : iIndepFun (fun i : ι=>fun ω : GaussianSpace ι=>c i*ω i) (gaussianProduct ι) := by
    simpa only [Function.comp_def] using
      (gaussianProduct_independent (ι:=ι)).comp (fun i x=>c i*x)
        (fun _=>measurable_const.mul measurable_id)
  have hexp (i : ι) : Integrable (fun ω : GaussianSpace ι=>Real.exp (t*(c i*ω i)))
      (gaussianProduct ι) := by
    have hh := gaussianProduct_integrable (E:=ℝ) i (fun x=>Real.exp ((t*c i)*x))
      (gaussian_integrable_exp 0 1 (t*c i))
    simpa only [mul_assoc] using hh
  have h := hi.integrable_exp_mul_sum (fun i=>by fun_prop)
    (s:=s) (t:=t) (fun i _=>hexp i)
  simpa only [gaussianLinearForm,Finset.sum_apply] using h

theorem gaussianLinearForm_mgf (s : Finset ι) (c : ι→ℝ) (t : ℝ) :
    (∫ω,Real.exp (t*gaussianLinearForm s c ω) ∂gaussianProduct ι)=
      Real.exp ((∑i∈s,c i^2)*t^2/2) := by
  have hi : iIndepFun (fun i : ι=>fun ω : GaussianSpace ι=>c i*ω i) (gaussianProduct ι) := by
    simpa only [Function.comp_def] using
      (gaussianProduct_independent (ι:=ι)).comp (fun i x=>c i*x)
        (fun _=>measurable_const.mul measurable_id)
  have h := hi.mgf_sum (fun i=>by fun_prop) s (t:=t)
  change (∫ω,Real.exp (t*gaussianLinearForm s c ω) ∂gaussianProduct ι)=_
  rw [show (∫ω,Real.exp (t*gaussianLinearForm s c ω) ∂gaussianProduct ι)=
      ∏i∈s,mgf (fun ω=>c i*ω i) (gaussianProduct ι) t by
    simpa only [mgf,gaussianLinearForm,Finset.sum_apply] using h]
  have hm (i:ι) : mgf (fun ω=>c i*ω i) (gaussianProduct ι) t=
      Real.exp (c i^2*t^2/2) := by
    change (∫ω,Real.exp (t*(c i*ω i)) ∂gaussianProduct ι)=_
    rw [gaussianProduct_integral i (fun x : ℝ=>Real.exp (t*(c i*x)))
      (show Continuous (fun x : ℝ=>Real.exp (t*(c i*x))) by fun_prop).stronglyMeasurable]
    have h := mgf_gaussianReal (X:=id) (p:=gaussianReal 0 1) Measure.map_id (t*c i)
    calc
      _ = ∫x : ℝ,Real.exp ((t*c i)*x) ∂gaussianReal 0 1 := by
        exact integral_congr_ae (Filter.Eventually.of_forall (fun x : ℝ=>
          congrArg Real.exp (mul_assoc t (c i) x).symm))
      _ = Real.exp ((t*c i)^2/2) := by simpa only [mgf,id_eq,zero_mul,
        NNReal.coe_one,one_mul,zero_add] using h
      _ = _ := congrArg Real.exp (by ring)
  simp_rw [hm]
  rw [←Real.exp_sum]
  congr 1
  simp only [Finset.sum_div,Finset.sum_mul]

theorem gaussianLinearForm_integrable_abs_pow (s : Finset ι) (c : ι→ℝ) (q : ℕ) :
    Integrable (fun ω=>|gaussianLinearForm s c ω|^q) (gaussianProduct ι) := by
  have h := integrable_pow_abs_mul_exp_of_integrable_exp_mul
    (X:=gaussianLinearForm s c) (v:=0) (t:=1) (by norm_num)
    (gaussianLinearForm_integrable_exp s c (0+1))
    (gaussianLinearForm_integrable_exp s c (0-1)) q
  simpa using h

theorem abs_pow_le_two_exp (x t : ℝ) (ht : 0<t) (q : ℕ) :
    |x|^q≤(q.factorial:ℝ)/t^q*(Real.exp (t*x)+Real.exp (-t*x)) := by
  have hfact : (0:ℝ)<q.factorial := by exact_mod_cast Nat.factorial_pos q
  have he := Real.pow_div_factorial_le_exp (t*|x|) (mul_nonneg ht.le (abs_nonneg x)) q
  have hexp : Real.exp (t*|x|)≤Real.exp (t*x)+Real.exp (-t*x) := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-t*x)]
    · rw [abs_of_nonpos hx]; have h : t*(-x)=-t*x := by ring
      rw [h]; linarith [Real.exp_pos (t*x)]
  have hh := (div_le_iff₀ hfact).mp (he.trans hexp)
  rw [mul_pow] at hh
  calc
    |x|^q ≤ (Real.exp (t*x)+Real.exp (-t*x))*(q.factorial:ℝ)/t^q :=
      (le_div_iff₀ (pow_pos ht q)).mpr (by nlinarith only [hh])
    _ = _ := by ring

theorem gaussianLinearForm_abs_moment_le (s : Finset ι) (c : ι→ℝ)
    (t : ℝ) (ht : 0<t) (q : ℕ) :
    (∫ω,|gaussianLinearForm s c ω|^q ∂gaussianProduct ι)≤
      (q.factorial:ℝ)/t^q*(2*Real.exp ((∑i∈s,c i^2)*t^2/2)) := by
  have h := integral_mono (gaussianLinearForm_integrable_abs_pow s c q)
    (((gaussianLinearForm_integrable_exp s c t).add
      (gaussianLinearForm_integrable_exp s c (-t))).const_mul ((q.factorial:ℝ)/t^q))
    (fun ω=>abs_pow_le_two_exp (gaussianLinearForm s c ω) t ht q)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (gaussianLinearForm_integrable_exp s c t)
    (gaussianLinearForm_integrable_exp s c (-t)),gaussianLinearForm_mgf,
    gaussianLinearForm_mgf,neg_sq] at h
  simpa only [two_mul] using h


/-- Restrict to any finite injectively indexed collection of the actual
independent coordinates. -/
theorem gaussian_subfamily_abs_moment_le {J : Type*} (e : J↪ι)
    (s : Finset J) (c : J→ℝ) (t : ℝ) (ht : 0<t) (q : ℕ) :
    (∫ω,(|∑j∈s,c j*ω (e j)|)^q ∂gaussianProduct ι)≤
      (q.factorial:ℝ)/t^q*(2*Real.exp ((∑j∈s,c j^2)*t^2/2)) := by
  classical
  have h := gaussianLinearForm_abs_moment_le (s.image e) (Function.extend e c 0) t ht q
  simpa only [gaussianLinearForm,Finset.sum_image e.injective.injOn,
    e.injective.extend_apply] using h

theorem gaussian_subfamily_integrable_abs_pow {J : Type*} (e : J↪ι)
    (s : Finset J) (c : J→ℝ) (q : ℕ) :
    Integrable (fun ω : GaussianSpace ι=>(|∑j∈s,c j*ω (e j)|)^q) (gaussianProduct ι) := by
  classical
  have h := gaussianLinearForm_integrable_abs_pow (s.image e) (Function.extend e c 0) q
  simpa only [gaussianLinearForm,Finset.sum_image e.injective.injOn,
    e.injective.extend_apply] using h

/-- A Gaussian form with variance at most `2/d` has a fixed exponential
bound on its `2d`th moment. The constant does not depend on `d`. -/
theorem gaussian_subfamily_dimension_moment {J : Type*} (e : J↪ι)
    (s : Finset J) (c : J→ℝ) (d : ℕ) (hd : 0<d)
    (hc : (∑j∈s,c j^2)≤2/(d:ℝ)) :
    (∫ω,(|∑j∈s,c j*ω (e j)|)^(2*d) ∂gaussianProduct ι)≤
      (8*Real.exp 1)^d := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have h := gaussian_subfamily_abs_moment_le e s c d hdR (2*d)
  have hvar : (∑j∈s,c j^2)*(d:ℝ)^2/2≤d := by
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (d:ℝ))
    have he : (2/(d:ℝ))*(d:ℝ)^2=2*d := by field_simp; ring
    rw [he] at hh
    linarith
  have hf : ((2*d).factorial:ℝ)/(d:ℝ)^(2*d)≤4^d := by
    apply (div_le_iff₀ (pow_pos hdR _)).mpr
    have hh : ((2*d).factorial:ℝ)≤(2*(d:ℝ))^(2*d) := by
      exact_mod_cast Nat.factorial_le_pow (2*d)
    calc
      _ ≤ (2*(d:ℝ))^(2*d) := hh
      _ = _ := by rw [mul_pow,pow_mul (2:ℝ) 2 d]; norm_num
  have he : Real.exp (d:ℝ)=(Real.exp 1)^d := by
    simpa using (Real.exp_nat_mul 1 d)
  have htwo : (2:ℝ)≤2^d := by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hd
  calc
    _ ≤ ((2*d).factorial:ℝ)/(d:ℝ)^(2*d)*(2*Real.exp ((∑j∈s,c j^2)*(d:ℝ)^2/2)) := h
    _ ≤ 4^d*(2*Real.exp (d:ℝ)) :=
      mul_le_mul hf (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvar) (by norm_num))
        (by positivity) (by positivity)
    _ = 2*(4*Real.exp 1)^d := by rw [he,mul_pow]; ring
    _ ≤ 2^d*(4*Real.exp 1)^d := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by rw [←mul_pow]; congr 1; ring

end PolynomialWigner
