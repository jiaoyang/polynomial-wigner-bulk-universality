import PolynomialWigner.WeightedPoissonCounting
import PolynomialWigner.LoopEquations

/-! The finite-weight regularized Cauchy kernel and its actual microscopic
pole profile. These estimates are uniform in the atom location. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 800000

/-- Dividing the decaying regularized resolvent by its finite-measure weight. -/
def weightedCauchyKernel (z : ℂ) (a : ℝ) : ℂ :=
  z+(1+z^2)*((a:ℂ)-z)⁻¹

 theorem weightedCauchyKernel_eq {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    weightedCauchyKernel z a=((1+a^2:ℝ):ℂ)*((a:ℂ)-z)⁻¹-(a:ℂ) := by
  have hn : (a:ℂ)-z≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    exact hz hi
  dsimp [weightedCauchyKernel]
  push_cast
  field_simp
  ring

 theorem weightedCauchyKernel_im {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    (weightedCauchyKernel z a).im=(1+a^2)*z.im/Complex.normSq ((a:ℂ)-z) := by
  rw [weightedCauchyKernel_eq hz]
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,sub_zero,Complex.inv_im,Complex.sub_im,zero_sub,neg_neg]
  ring

 theorem weightedCauchyKernel_im_nonneg {z : ℂ} (hz : 0≤z.im) (a : ℝ) :
    0≤(weightedCauchyKernel z a).im := by
  by_cases h : z.im=0
  · simp [weightedCauchyKernel,Complex.mul_im,Complex.mul_re,Complex.inv_im,
      pow_two,h]
  · rw [weightedCauchyKernel_im h]
    exact div_nonneg (mul_nonneg (by positivity) hz) (Complex.normSq_nonneg _)

 theorem norm_weightedCauchyKernel_le {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    ‖weightedCauchyKernel z a‖≤‖z‖+(1+‖z‖^2)/|z.im| := by
  calc
    _≤‖z‖+‖1+z^2‖*‖((a:ℂ)-z)⁻¹‖ := by
      change ‖z+(1+z^2)*((a:ℂ)-z)⁻¹‖≤_
      rw [←norm_mul]
      exact norm_add_le _ _
    _≤‖z‖+(1+‖z‖^2)*(1/|z.im|) := by
      apply add_le_add_left
      apply mul_le_mul _ (norm_reciprocal_le_im a hz) (norm_nonneg _) (by positivity)
      rw [←norm_pow,←norm_one (α:=ℂ)]
      exact norm_add_le _ _
    _=_ := by ring

 theorem exists_scaled_weightedCauchyKernel_bound (f : ℝ →C_c ℝ) :
    ∃B:ℝ,0≤B ∧ ∀x a y:ℝ,0<y → y≤1 → f x≠0 →
      ‖(y:ℂ)*weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a‖≤B := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  let M := |R|+1
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨M+(1+M^2),by positivity,?_⟩
  intro x a y hy hy1 hx
  have hxR0 : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
  have hxR : |x|≤|R| := hxR0.trans (le_abs_self _)
  have hz : (((x:ℂ)+(y:ℂ)*Complex.I):ℂ).im=y := by simp
  have hn : ‖(x:ℂ)+(y:ℂ)*Complex.I‖≤M := by
    calc
      _≤‖(x:ℂ)‖+‖(y:ℂ)*Complex.I‖ := norm_add_le _ _
      _=|x|+y := by simp [norm_mul,hy.le,abs_of_nonneg]
      _≤M := by dsimp [M]; linarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  calc
    _≤y*(‖(x:ℂ)+(y:ℂ)*Complex.I‖+(1+‖(x:ℂ)+(y:ℂ)*Complex.I‖^2)/y) := by
      apply mul_le_mul_of_nonneg_left _ hy.le
      simpa only [hz,abs_of_pos hy] using norm_weightedCauchyKernel_le (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa only [hz] using hy.ne') a
    _=y*‖(x:ℂ)+(y:ℂ)*Complex.I‖+1+‖(x:ℂ)+(y:ℂ)*Complex.I‖^2 := by field_simp; ring
    _≤M+(1+M^2) := by
      have hprod := mul_le_mul_of_nonneg_right hy1 (norm_nonneg ((x:ℂ)+(y:ℂ)*Complex.I))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith

 theorem tendsto_scaled_reciprocal_profile (a c u : ℝ) :
    Tendsto (fun n:ℕ=>(atomRecoveryHeight n:ℂ)*
      ((a:ℂ)-((c+atomRecoveryHeight n*u:ℝ):ℂ)-(atomRecoveryHeight n:ℂ)*Complex.I)⁻¹)
      atTop (𝓝 (if a=c then -((u:ℂ)+Complex.I)⁻¹ else 0)) := by
  by_cases hac : a=c
  · subst c
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    have hy : (atomRecoveryHeight n:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (atomRecoveryHeight_pos n).ne'
    have hu : (u:ℂ)+Complex.I≠0 := by intro h; have := congrArg Complex.im h; simpa using this
    simp only [if_pos rfl,Complex.ofReal_add,Complex.ofReal_mul]
    rw [show (a:ℂ)-((a:ℂ)+(atomRecoveryHeight n:ℂ)*(u:ℂ))-
      (atomRecoveryHeight n:ℂ)*Complex.I =
      -(atomRecoveryHeight n:ℂ)*((u:ℂ)+Complex.I) by ring]
    rw [mul_inv_rev,inv_neg]
    field_simp
    <;> ring
  · have hh : Tendsto (fun n:ℕ=>(atomRecoveryHeight n:ℂ)) atTop (𝓝 0) := tendsto_atomRecoveryHeight.ofReal
    have hd : (a:ℂ)-(c:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr hac
    have hden : Tendsto (fun n:ℕ=>(a:ℂ)-((c+atomRecoveryHeight n*u:ℝ):ℂ)-
        (atomRecoveryHeight n:ℂ)*Complex.I) atTop (𝓝 ((a:ℂ)-(c:ℂ))) := by
      simpa only [zero_mul,add_zero,sub_zero] using
        (tendsto_const_nhds.sub ((tendsto_const_nhds.add (tendsto_atomRecoveryHeight.mul_const u)).ofReal)).sub
          (hh.mul_const Complex.I)
    simpa only [if_neg hac,zero_mul] using hh.mul (hden.inv₀ hd)

 theorem tendsto_scaled_weightedCauchyKernel_profile (a c u : ℝ) :
    Tendsto (fun n:ℕ=>(atomRecoveryHeight n:ℂ)*weightedCauchyKernel
      (((c+atomRecoveryHeight n*u:ℝ):ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I) a)
      atTop (𝓝 (if a=c then -((1+c^2:ℝ):ℂ)*((u:ℂ)+Complex.I)⁻¹ else 0)) := by
  have hy : Tendsto (fun n:ℕ=>(atomRecoveryHeight n:ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using tendsto_atomRecoveryHeight.ofReal
  have hz : Tendsto (fun n:ℕ=>((c+atomRecoveryHeight n*u:ℝ):ℂ)+
      (atomRecoveryHeight n:ℂ)*Complex.I) atTop (𝓝 (c:ℂ)) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      (((tendsto_const_nhds (x:=c)).add (tendsto_atomRecoveryHeight.mul_const u)).ofReal).add
        (hy.mul_const Complex.I)
  have h := (hy.mul hz).add (((tendsto_const_nhds (x:=(1:ℂ))).add (hz.pow 2)).mul
    (tendsto_scaled_reciprocal_profile a c u))
  convert h using 1
  · ext n
    dsimp [weightedCauchyKernel]
    rw [sub_add_eq_sub_sub]
    ring
  · by_cases hac : a=c <;> simp [hac] <;> push_cast <;> ring

theorem continuous_weightedCauchyKernel {y : ℝ} (hy : y≠0) :
    Continuous (fun p : ℝ×ℝ=>weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2) := by
  have hz : Continuous (fun p : ℝ×ℝ=>(p.1:ℂ)+(y:ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add continuous_const
  exact hz.add ((continuous_const.add (hz.pow 2)).mul
    (((Complex.continuous_ofReal.comp continuous_snd).sub hz).inv₀ (fun p=>
      real_sub_ne_zero p.2 (by simpa using hy))))

def weightedCauchyDerivative (z : ℂ) (a : ℝ) : ℂ :=
  ((1+a^2:ℝ):ℂ)*((a:ℂ)-z)⁻¹^2

 theorem continuous_weightedCauchyDerivative {y : ℝ} (hy : y≠0) :
    Continuous (fun p : ℝ×ℝ=>weightedCauchyDerivative ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2) := by
  have hz : Continuous (fun p : ℝ×ℝ=>(p.1:ℂ)+(y:ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add continuous_const
  exact (Complex.continuous_ofReal.comp ((continuous_const (y:=(1:ℝ))).add (continuous_snd.pow 2))).mul
    ((((Complex.continuous_ofReal.comp continuous_snd).sub hz).inv₀ (fun p=>
      real_sub_ne_zero p.2 (by simpa using hy))).pow 2)

 theorem norm_weightedCauchyDerivative {z : ℂ} (hz : z.im≠0) (a : ℝ) :
    ‖weightedCauchyDerivative z a‖=(weightedCauchyKernel z a).im/z.im := by
  rw [weightedCauchyDerivative,norm_mul,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1+a^2),
    weightedCauchyKernel_im hz,Complex.normSq_eq_norm_sq]
  have hn : ‖(a:ℂ)-z‖≠0 := norm_ne_zero_iff.mpr (real_sub_ne_zero a hz)
  field_simp [hz,hn]
  ring

 theorem weightedCauchyKernel_im_eq_poisson {y : ℝ} (hy : 0<y) (x a : ℝ) :
    (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a).im=
      Real.pi*weightedPoissonKernel y⁻¹ x a := by
  rw [weightedCauchyKernel_eq (by simpa using hy.ne')]
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,sub_zero]
  rw [weightedPoissonKernel,poissonKernel_eq_resolvent_im (inv_pos.mpr hy),inv_inv]
  dsimp [nevanlinnaWeight]
  simp only [one_div,Complex.inv_im,Complex.sub_im,Complex.ofReal_im,Complex.add_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,
    add_zero,zero_add,zero_sub,neg_neg]
  field_simp [Real.pi_ne_zero]
  ring_nf
  simp only [mul_assoc,mul_inv_cancel₀ Real.pi_ne_zero,mul_one]


 theorem exists_weightedCauchyKernel_im_integral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀y:ℝ,0<y → y≤1 → ∀a:ℝ,
      (∫x,‖f x‖*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a).im)≤C := by
  let g : ℝ →C_c ℝ := ⟨⟨fun x=>‖f x‖,f.continuous.norm⟩,f.hasCompactSupport.norm⟩
  obtain ⟨C,hC,hb⟩ := exists_weighted_poisson_convolution_bound g
  refine ⟨Real.pi*C,mul_nonneg Real.pi_pos.le hC,?_⟩
  intro y hy hy1 a
  have hw : 0<nevanlinnaWeight a := by dsimp [nevanlinnaWeight]; positivity
  have he : (∫x,‖f x‖*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a).im)=
      Real.pi*((∫x,poissonKernel y⁻¹ (a-x)*g x)/nevanlinnaWeight a) := by
    simp_rw [weightedCauchyKernel_im_eq_poisson hy]
    rw [←integral_div,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>by dsimp [g,weightedPoissonKernel];ring)
  rw [he]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  have h := hb y⁻¹ (one_le_inv₀ hy |>.mpr hy1) a
  calc
    _≤‖∫x,poissonKernel y⁻¹ (a-x)*g x‖/nevanlinnaWeight a :=
      div_le_div_of_nonneg_right (le_abs_self _) hw.le
    _≤C := h

end PolynomialWigner
