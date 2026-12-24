import PolynomialWigner.WeightedCauchyKernel
import PolynomialWigner.SquaredCauchyApproximation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Cubic and derivative collision kernels. Their actual integrated limits
recover the full diagonal; bounds are uniform over all atom locations. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1400000

def weightedCauchyCubicIntegral (f : ℝ →C_c ℝ) (y a b c : ℝ) : ℝ :=
  y^2*∫x,f x*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a*
    conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).re*
    (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) c).im

def weightedCauchyDerivativePairIntegral (f : ℝ →C_c ℝ) (y a b : ℝ) : ℝ :=
  y^2*∫x,f x*(weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a*
    conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).im

def scaledCauchyProfile (y c u a : ℝ) : ℂ :=
  (y:ℂ)*weightedCauchyKernel (((c+y*u:ℝ):ℂ)+(y:ℂ)*Complex.I) a

 theorem continuous_scaledCauchyProfile {y : ℝ} (hy : y≠0) (c a : ℝ) :
    Continuous (fun u=>scaledCauchyProfile y c u a) :=
  continuous_const.mul ((continuous_weightedCauchyKernel hy).comp
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const))

 theorem integrable_weightedCauchyCubic (f : ℝ →C_c ℝ) {y : ℝ} (hy : y≠0) (a b c : ℝ) :
    Integrable (fun x=>f x*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a*
      conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).re*
      (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) c).im) := by
  have h (a : ℝ) := (continuous_weightedCauchyKernel hy).comp (continuous_id.prodMk (continuous_const (y:=a)))
  exact ((f.continuous.mul (Complex.continuous_re.comp ((h a).mul (Complex.continuous_conj.comp (h b))))).mul (Complex.continuous_im.comp (h c))).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mul_right.mul_right)

 theorem integrable_weightedCauchyDerivativePair (f : ℝ →C_c ℝ) {y : ℝ} (hy : y≠0) (a b : ℝ) :
    Integrable (fun x=>f x*(weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a*
      conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).im) := by
  have hD := (continuous_weightedCauchyDerivative hy).comp (continuous_id.prodMk (continuous_const (y:=a)))
  have hR := (continuous_weightedCauchyKernel hy).comp (continuous_id.prodMk (continuous_const (y:=b)))
  exact (f.continuous.mul (Complex.continuous_im.comp (hD.mul (Complex.continuous_conj.comp hR)))).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

 theorem scaled_weightedCauchyKernel_center_im {y : ℝ} (hy : y≠0) (c u : ℝ) :
    y*(weightedCauchyKernel (((c+y*u:ℝ):ℂ)+(y:ℂ)*Complex.I) c).im=(1+c^2)/(1+u^2) := by
  rw [weightedCauchyKernel_im (by simpa using hy)]
  have hn : Complex.normSq ((c:ℂ)-(((c+y*u:ℝ):ℂ)+(y:ℂ)*Complex.I))=y^2*(1+u^2) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.add_re,
      Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      sub_zero,add_zero,Complex.sub_im,Complex.add_im,Complex.mul_im,mul_one,zero_add,zero_sub]
    ring
  rw [hn]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
  field_simp
  ring

 theorem scaled_weightedCauchyDerivative_center {y : ℝ} (hy : y≠0) (a u : ℝ) :
    (y:ℂ)^2*weightedCauchyDerivative (((a+y*u:ℝ):ℂ)+(y:ℂ)*Complex.I) a=
      ((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2 := by
  have hyc : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy
  have he : (a:ℂ)-(((a+y*u:ℝ):ℂ)+(y:ℂ)*Complex.I)=-(y:ℂ)*((u:ℂ)+Complex.I) := by push_cast;ring
  have hu : (u:ℂ)+Complex.I≠0 := by intro h; have := congrArg Complex.im h; simpa using this
  dsimp [weightedCauchyDerivative]
  rw [he,mul_inv_rev,inv_neg]
  field_simp [hyc,hu]
  <;> ring

 theorem weightedCauchyCubicIntegral_profile (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (a b c : ℝ) :
    weightedCauchyCubicIntegral f y a b c =
      ∫u,f (c+y*u)*(scaledCauchyProfile y c u a*conj (scaledCauchyProfile y c u b)).re*
        ((1+c^2)/(1+u^2)) := by
  let G : ℝ → ℝ := fun x=>f x*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a*
    conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).re*
    (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) c).im
  have hchange : (∫u,G (c+y*u))=y⁻¹*(∫x,G x) := by
    rw [Measure.integral_comp_mul_left (fun t=>G (c+t)) y,integral_add_left_eq_self]
    simp only [smul_eq_mul,abs_of_pos (inv_pos.mpr hy)]
  have he (u : ℝ) : f (c+y*u)*(scaledCauchyProfile y c u a*conj (scaledCauchyProfile y c u b)).re*
      ((1+c^2)/(1+u^2))=y^3*G (c+y*u) := by
    rw [←scaled_weightedCauchyKernel_center_im hy.ne' c u]
    simp only [scaledCauchyProfile,map_mul,Complex.conj_ofReal]
    have hh (v w:ℂ) : ((y:ℂ)*v*((y:ℂ)*w)).re=y^2*(v*w).re := by
      rw [show (y:ℂ)*v*((y:ℂ)*w)=(y:ℂ)^2*(v*w) by ring]
      simp [←Complex.ofReal_pow,Complex.mul_re]
    rw [hh]
    dsimp [G]
    ring
  simp_rw [he]
  rw [integral_const_mul,hchange]
  change y^2*(∫x,G x)=_
  field_simp
  <;> ring

 theorem weightedCauchyDerivativePairIntegral_profile (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (a b : ℝ) :
    weightedCauchyDerivativePairIntegral f y a b =
      ∫u,f (a+y*u)*(((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
        conj (scaledCauchyProfile y a u b)).im := by
  let G : ℝ → ℝ := fun x=>f x*(weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a*
    conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) b)).im
  have hchange : (∫u,G (a+y*u))=y⁻¹*(∫x,G x) := by
    rw [Measure.integral_comp_mul_left (fun t=>G (a+t)) y,integral_add_left_eq_self]
    simp only [smul_eq_mul,abs_of_pos (inv_pos.mpr hy)]
  have he (u : ℝ) : f (a+y*u)*(((1+a^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹^2*
      conj (scaledCauchyProfile y a u b)).im=y^3*G (a+y*u) := by
    rw [←scaled_weightedCauchyDerivative_center hy.ne' a u]
    simp only [scaledCauchyProfile,map_mul,Complex.conj_ofReal]
    have hh (v w:ℂ) : ((y:ℂ)^2*v*((y:ℂ)*w)).im=y^3*(v*w).im := by
      rw [show (y:ℂ)^2*v*((y:ℂ)*w)=(y:ℂ)^3*(v*w) by ring]
      simp [←Complex.ofReal_pow,Complex.mul_im]
    rw [hh]
    dsimp [G]
    ring
  simp_rw [he]
  rw [integral_const_mul,hchange]
  change y^2*(∫x,G x)=_
  field_simp
  <;> ring

theorem exists_weightedCauchyCubicIntegral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀y:ℝ,0<y → y≤1 → ∀a b c:ℝ,
      ‖weightedCauchyCubicIntegral f y a b c‖≤C := by
  obtain ⟨B,hB,hb⟩ := exists_scaled_weightedCauchyKernel_bound f
  obtain ⟨C,hC,hc⟩ := exists_weightedCauchyKernel_im_integral_bound f
  refine ⟨B^2*C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro y hy hy1 a b c
  let R : ℝ → ℝ → ℂ := fun a x=>weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a
  have hcont (a : ℝ) : Continuous (R a) :=
    (continuous_weightedCauchyKernel hy.ne').comp (continuous_id.prodMk (continuous_const (y:=a)))
  have him (a x : ℝ) : 0≤(R a x).im :=
    weightedCauchyKernel_im_nonneg (by simpa using hy.le) a
  have hi : Integrable (fun x=>‖f x‖*(R c x).im) :=
    (f.continuous.norm.mul (Complex.continuous_im.comp (hcont c))).integrable_of_hasCompactSupport
      f.hasCompactSupport.norm.mul_right
  have hpoint (x : ℝ) : ‖y^2*(f x*(R a x*conj (R b x)).re*(R c x).im)‖≤
      B^2*(‖f x‖*(R c x).im) := by
    by_cases hx : f x=0
    · simp [hx]
    have ha : y*‖R a x‖≤B := by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] using hb x a y hy hy1 hx
    have hb' : y*‖R b x‖≤B := by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] using hb x b y hy hy1 hx
    have hr : |(R a x*conj (R b x)).re|≤‖R a x‖*‖R b x‖ := by
      simpa only [norm_mul,RCLike.norm_conj] using Complex.abs_re_le_norm (R a x*conj (R b x))
    have hh : y^2*|(R a x*conj (R b x)).re|≤B^2 := by
      calc
        _≤y^2*(‖R a x‖*‖R b x‖) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
        _=(y*‖R a x‖)*(y*‖R b x‖) := by ring
        _≤B*B := mul_le_mul ha hb' (mul_nonneg hy.le (norm_nonneg _)) hB
        _=B^2 := by ring
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y),abs_of_nonneg (him c x)]
    calc
      _=(y^2*|(R a x*conj (R b x)).re|)*(|f x| *(R c x).im) := by ring
      _≤B^2*(|f x| *(R c x).im) := mul_le_mul_of_nonneg_right hh (mul_nonneg (abs_nonneg _) (him c x))
  unfold weightedCauchyCubicIntegral
  rw [←integral_const_mul]
  calc
    _≤∫x,‖y^2*(f x*(R a x*conj (R b x)).re*(R c x).im)‖ := norm_integral_le_integral_norm _
    _≤∫x,B^2*(‖f x‖*(R c x).im) := integral_mono
      ((integrable_weightedCauchyCubic f hy.ne' a b c).const_mul (y^2)).norm
      (hi.const_mul _) hpoint
    _=B^2*(∫x,‖f x‖*(R c x).im) := integral_const_mul _ _
    _≤B^2*C := mul_le_mul_of_nonneg_left (hc y hy hy1 c) (sq_nonneg _)

 theorem exists_weightedCauchyDerivativePairIntegral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀y:ℝ,0<y → y≤1 → ∀a b:ℝ,
      ‖weightedCauchyDerivativePairIntegral f y a b‖≤C := by
  obtain ⟨B,hB,hb⟩ := exists_scaled_weightedCauchyKernel_bound f
  obtain ⟨C,hC,hc⟩ := exists_weightedCauchyKernel_im_integral_bound f
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro y hy hy1 a b
  let R : ℝ → ℝ → ℂ := fun a x=>weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a
  let D : ℝ → ℂ := fun x=>weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a
  have hcont : Continuous (R a) :=
    (continuous_weightedCauchyKernel hy.ne').comp (continuous_id.prodMk (continuous_const (y:=a)))
  have him (x : ℝ) : 0≤(R a x).im := weightedCauchyKernel_im_nonneg (by simpa using hy.le) a
  have hi : Integrable (fun x=>‖f x‖*(R a x).im) :=
    (f.continuous.norm.mul (Complex.continuous_im.comp hcont)).integrable_of_hasCompactSupport
      f.hasCompactSupport.norm.mul_right
  have hpoint (x : ℝ) : ‖y^2*(f x*(D x*conj (R b x)).im)‖≤B*(‖f x‖*(R a x).im) := by
    by_cases hx : f x=0
    · simp [hx]
    have hb' : y*‖R b x‖≤B := by simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] using hb x b y hy hy1 hx
    have hr : |(D x*conj (R b x)).im|≤‖D x‖*‖R b x‖ := by
      simpa only [norm_mul,RCLike.norm_conj] using Complex.abs_im_le_norm (D x*conj (R b x))
    have hd : ‖D x‖=(R a x).im/y := by
      simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] using
        norm_weightedCauchyDerivative (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne') a
    have hh : y^2*|(D x*conj (R b x)).im|≤B*(R a x).im := by
      calc
        _≤y^2*(‖D x‖*‖R b x‖) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
        _=(R a x).im*(y*‖R b x‖) := by rw [hd];field_simp;ring
        _≤(R a x).im*B := mul_le_mul_of_nonneg_left hb' (him x)
        _=_ := mul_comm _ _
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)]
    calc
      _=(y^2*|(D x*conj (R b x)).im|)*|f x| := by ring
      _≤(B*(R a x).im)*|f x| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _=B*(|f x| *(R a x).im) := by ring
  unfold weightedCauchyDerivativePairIntegral
  rw [←integral_const_mul]
  calc
    _≤∫x,‖y^2*(f x*(D x*conj (R b x)).im)‖ := norm_integral_le_integral_norm _
    _≤∫x,B*(‖f x‖*(R a x).im) := integral_mono
      ((integrable_weightedCauchyDerivativePair f hy.ne' a b).const_mul (y^2)).norm
      (hi.const_mul _) hpoint
    _=B*(∫x,‖f x‖*(R a x).im) := integral_const_mul _ _
    _≤B*C := mul_le_mul_of_nonneg_left (hc y hy hy1 a) hB

end PolynomialWigner
