import PolynomialWigner.OrthogonalHierarchyIntensity
import PolynomialWigner.PoissonLinearRecovery
import PolynomialWigner.PoissonInteractionRecovery

/-! The genuine first mixed orthogonal loop, in the real form that detects
multiple atoms. All horizontal integrations use actual polynomial anchor bounds. -/
noncomputable section
open scoped Topology CompactlySupported BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1200000

def mixedLoopCollision (s : AnchoredCountingState) (z : ℂ) : ℝ :=
  ‖anchoredNevanlinna s z‖^2*(anchoredNevanlinna s z).im +
    (anchoredDerivative s z*starRingEnd ℂ (anchoredNevanlinna s z)).im -
    (anchoredNevanlinna s z).im +
    2*(anchoredInteraction s z (starRingEnd ℂ z)).im

lemma mixedLoopCollision_eq_im (s : AnchoredCountingState) (z : ℂ) :
    mixedLoopCollision s z=(anchoredLoopIntegrand .one s z
      (fun _ : Fin 1=>starRingEnd ℂ z)).im := by
  simp only [anchoredLoopIntegrand,Beta.value,excludedProduct,Fin.prod_univ_one,
    Fin.sum_univ_one,Finset.univ_unique,Finset.erase_singleton,Finset.prod_empty,Finset.prod_singleton,Finset.sum_singleton,mul_one,
    anchoredNevanlinna_conj]
  norm_num only [sub_self,sub_zero,one_div,div_one,show (2:ℂ)-1=1 by norm_num]
  dsimp [mixedLoopCollision]
  rw [←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,pow_two,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.one_im,Complex.one_re,
    Complex.ofReal_ofNat,Complex.ofReal_im,Complex.ofReal_re]
  ring

lemma exactHierarchy_mixedLoopCollision (ν : Measure AnchoredCountingState)
    (hh : ExactAnchoredHierarchy ν .one) {z : ℂ} (hz : z.im≠0) :
    Integrable (fun s=>mixedLoopCollision s z) ν ∧ (∫s,mixedLoopCollision s z ∂ν)=0 := by
  have hv : (starRingEnd ℂ z).im≠0 := by simpa using neg_ne_zero.mpr hz
  obtain ⟨hi,he⟩ := hh 1 z hz (fun _=>starRingEnd ℂ z) (fun _=>hv)
  refine ⟨?_,?_⟩
  · simpa only [mixedLoopCollision_eq_im] using hi.im
  · simp only [mixedLoopCollision_eq_im]
    change (∫s,RCLike.im (anchoredLoopIntegrand .one s z (fun _:Fin 1=>starRingEnd ℂ z)) ∂ν)=0
    rw [integral_im hi,he]
    rfl

lemma continuous_horizontal_anchoredDerivative (s : AnchoredCountingState)
    {y : ℝ} (hy : y≠0) :
    Continuous (fun x:ℝ=>anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hasDerivAt_anchoredDerivative s (z:=(x:ℂ)+(y:ℂ)*Complex.I)
    (by simpa using hy)).continuousAt.comp (f:=fun t:ℝ=>(t:ℂ)+(y:ℂ)*Complex.I)
      (by fun_prop)

lemma continuous_horizontal_anchoredInteraction_conj (s : AnchoredCountingState)
    {y : ℝ} (hy : 0<y) :
    Continuous (fun x:ℝ=>anchoredInteraction s ((x:ℂ)+(y:ℂ)*Complex.I)
      (starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I))) := by
  have he (x:ℝ) : (x:ℂ)+(y:ℂ)*Complex.I≠starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I) := by
    intro h
    have hh := congrArg Complex.im h
    simp only [Complex.conj_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add] at hh
    linarith
  simp_rw [anchoredInteraction,if_neg (he _)]
  have hc := continuous_horizontal_anchoredNevanlinna s hy
  have hn : Continuous (fun x:ℝ=>anchoredDerivative s (starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I))) := by
    have heq (x:ℝ) : starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I)=(x:ℂ)+((-y:ℝ):ℂ)*Complex.I := by simp
    simp_rw [heq]
    exact continuous_horizontal_anchoredDerivative s (neg_ne_zero.mpr hy.ne')
  have hp : Continuous (fun x:ℝ=>(x:ℂ)+(y:ℂ)*Complex.I) := by fun_prop
  have hdiff : Continuous (fun x:ℝ=>((x:ℂ)+(y:ℂ)*Complex.I)-starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I)) :=
    hp.sub (continuous_star.comp hp)
  exact ((hc.sub (by simpa only [anchoredNevanlinna_conj] using continuous_star.comp hc)).sub
    (hdiff.mul hn)).div
    (hdiff.pow 2) (fun x=>pow_ne_zero 2 (sub_ne_zero.mpr (he x)))

lemma continuous_horizontal_mixedLoopCollision (s : AnchoredCountingState)
    {y : ℝ} (hy : 0<y) :
    Continuous (fun x:ℝ=>mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I)) := by
  have h := continuous_horizontal_anchoredNevanlinna s hy
  unfold mixedLoopCollision
  exact (((h.norm.pow 2).mul (Complex.continuous_im.comp h)).add
    (Complex.continuous_im.comp ((continuous_horizontal_anchoredDerivative s hy.ne').mul
      (continuous_star.comp h)))).sub (Complex.continuous_im.comp h) |>.add
    (continuous_const.mul (Complex.continuous_im.comp (continuous_horizontal_anchoredInteraction_conj s hy)))

lemma continuous_mixedLoopCollision {z : ℂ} (hz : z.im≠0) :
    Continuous (fun s=>mixedLoopCollision s z) := by
  simp_rw [mixedLoopCollision_eq_im]
  exact Complex.continuous_im.comp (continuous_anchoredLoopIntegrand .one hz
    (fun _=>by simpa using neg_ne_zero.mpr hz))

lemma integrable_horizontal_anchor_bounded
    (ν : Measure AnchoredCountingState) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s:AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ →C_c ℝ) (F : ℝ → AnchoredCountingState → ℝ)
    (hx : ∀s,Continuous (fun x=>F x s)) (hs : ∀x,Measurable (F x))
    (d : ℕ) {C : ℝ} (hC : 0≤C)
    (hb : ∀x,f x≠0 → ∀s,‖F x s‖≤C*(1+‖s.val.2‖)^d) :
    Integrable (Function.uncurry (fun x s=>f x*F x s)) (volume.prod ν) := by
  have hi : Integrable (fun s:AnchoredCountingState=>C*(1+‖s.val.2‖)^d) ν := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using integrable_anchor_polynomial_exp ν ha he hC d 0
  have hprod := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod hi
  apply hprod.mono' ?_ (Eventually.of_forall fun p=>?_)
  · apply Measurable.aestronglyMeasurable
    apply measurable_uncurry_of_continuous_of_measurable
    · intro s
      exact f.continuous.mul (hx s)
    · intro x
      exact measurable_const.mul (hs x)
  · dsimp only [Function.uncurry]
    change ‖f p.1*F p.1 p.2‖≤‖f p.1‖*(C*(1+‖p.2.val.2‖)^d)
    by_cases hfx : f p.1=0
    · simp [hfx]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb p.1 hfx p.2) (norm_nonneg _)

lemma norm_mixedLoopCollision_le (s : AnchoredCountingState) {z : ℂ} {y A : ℝ}
    (hy : 0<y) (hzim : z.im=y) (hA : 0≤A)
    (hb : ‖anchoredNevanlinna s z‖≤A*(1+‖s.val.2‖)) :
    ‖mixedLoopCollision s z‖≤(A^3+A^2/y+A+2*A/y^2)*(1+‖s.val.2‖)^3 := by
  let H := 1+‖s.val.2‖
  have hH : 1≤H := by dsimp [H]; linarith [norm_nonneg s.val.2]
  have hD : ‖anchoredDerivative s z‖≤(A/y)*H := by
    have h := norm_anchoredDerivative_le_norm_div_im s (by rw [hzim]; exact hy)
    rw [hzim] at h
    exact h.trans ((div_le_div_of_nonneg_right hb hy.le).trans_eq (by dsimp [H]; ring))
  have hI : ‖anchoredInteraction s z (starRingEnd ℂ z)‖≤(A/y^2)*H := by
    have h := norm_anchoredInteraction_same_or_conj s (by rw [hzim]; exact hy) (Or.inr rfl)
    rw [hzim] at h
    exact h.trans ((div_le_div_of_nonneg_right hb (sq_nonneg _)).trans_eq (by dsimp [H]; ring))
  have hcube : ‖‖anchoredNevanlinna s z‖^2*(anchoredNevanlinna s z).im‖≤A^3*H^3 := by
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ‖anchoredNevanlinna s z‖^2*‖anchoredNevanlinna s z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (sq_nonneg _)
      _ = ‖anchoredNevanlinna s z‖^3 := by ring
      _ ≤ (A*H)^3 := pow_le_pow_left₀ (norm_nonneg _) hb 3
      _ = _ := by ring
  have hder : ‖(anchoredDerivative s z*starRingEnd ℂ (anchoredNevanlinna s z)).im‖≤(A^2/y)*H^3 := by
    apply (Complex.abs_im_le_norm _).trans
    rw [norm_mul,Complex.norm_conj]
    calc
      _ ≤ ((A/y)*H)*(A*H) := mul_le_mul hD hb (norm_nonneg _) (by positivity)
      _ = (A^2/y)*H^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega : 2≤3)) (by positivity)
  have hlin : ‖(anchoredNevanlinna s z).im‖≤A*H^3 :=
    (Complex.abs_im_le_norm _).trans (hb.trans (mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_right₀ hH (by omega : 1≤3)) hA))
  have hint : ‖2*(anchoredInteraction s z (starRingEnd ℂ z)).im‖≤(2*A/y^2)*H^3 := by
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hI) (by norm_num)).trans
    have hh : H≤H^3 := by simpa using pow_le_pow_right₀ hH (by omega : 1≤3)
    calc
      _ = (2*A/y^2)*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  unfold mixedLoopCollision
  calc
    _ ≤ (‖‖anchoredNevanlinna s z‖^2*(anchoredNevanlinna s z).im‖+
        ‖(anchoredDerivative s z*starRingEnd ℂ (anchoredNevanlinna s z)).im‖)+
        ‖(anchoredNevanlinna s z).im‖+‖2*(anchoredInteraction s z (starRingEnd ℂ z)).im‖ := by
      exact (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans
        (add_le_add_right (norm_add_le _ _) _)) _)
    _ ≤ (A^3*H^3+(A^2/y)*H^3)+A*H^3+(2*A/y^2)*H^3 :=
      add_le_add (add_le_add (add_le_add hcube hder) hlin) hint
    _ = _ := by dsimp [H]; ring

theorem integrable_horizontal_mixedLoopCollision (ν : Measure AnchoredCountingState)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s:AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (Function.uncurry (fun x s=>f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I))) (volume.prod ν) := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.isBounded.exists_norm_le
  let A := (|R|+3+(|R|+1)^2)/y
  have hA : 0≤A := by dsimp [A]; positivity
  apply integrable_horizontal_anchor_bounded ν ha he f _
    (fun s=>continuous_horizontal_mixedLoopCollision s hy)
    (fun x=>(continuous_mixedLoopCollision (by simpa using hy.ne')).measurable)
    3 (C:=A^3+A^2/y+A+2*A/y^2) (by positivity)
  intro x hx s
  apply norm_mixedLoopCollision_le s hy (by simp) hA
  have hxR : |x|≤R := by simpa only [Real.norm_eq_abs] using hR x (subset_tsupport f hx)
  have h := norm_horizontal_nevanlinna_small_height s (abs_nonneg R) hy hy1 (hxR.trans (le_abs_self R))
  have hb : ‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖≤A*‖s.val.2‖ := by
    dsimp [A]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hy).mpr
    nlinarith
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) hA)

theorem expected_integrated_mixedLoopCollision_zero
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν] (hh : ExactAnchoredHierarchy ν .one)
    {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s:AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (fun s=>y^2*(∫x,f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I))) ν ∧
    (∫s,y^2*(∫x,f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I)) ∂ν)=0 := by
  have hi := integrable_horizontal_mixedLoopCollision ν ha he f hy hy1
  refine ⟨hi.integral_prod_right.const_mul _,?_⟩
  rw [integral_const_mul,←integral_integral_swap hi]
  have hp (x:ℝ) : (∫s,f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I) ∂ν)=0 := by
    rw [integral_const_mul,(exactHierarchy_mixedLoopCollision ν hh (z:=(x:ℂ)+(y:ℂ)*Complex.I)
      (by simpa using hy.ne')).2,mul_zero]
  simp_rw [hp]
  simp

lemma integrated_mixedLoopCollision_split (s : AnchoredCountingState) (f : ℝ →C_c ℝ)
    {y : ℝ} (hy : 0<y) :
    y^2*(∫x,f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I)) =
      (y^2*∫x,f x*‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
        (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im)+
      (y^2*∫x,f x*(anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)*
        starRingEnd ℂ (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I))).im)-
      (y^2*∫x,f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im)+
      2*(y^2*∫x,f x*(anchoredInteraction s ((x:ℂ)+(y:ℂ)*Complex.I)
        (starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I))).im) := by
  have hS := continuous_horizontal_anchoredNevanlinna s hy
  have hD := continuous_horizontal_anchoredDerivative s hy.ne'
  have hI := continuous_horizontal_anchoredInteraction_conj s hy
  have hc : Integrable (fun x:ℝ=>f x*‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
      (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im) :=
    ((f.continuous.mul (hS.norm.pow 2)).mul (Complex.continuous_im.comp hS)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right.mul_right)
  have hd : Integrable (fun x:ℝ=>f x*(anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)*
      starRingEnd ℂ (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I))).im) :=
    (f.continuous.mul (Complex.continuous_im.comp (hD.mul (continuous_star.comp hS)))).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have hl : Integrable (fun x:ℝ=>f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im) :=
    (f.continuous.mul (Complex.continuous_im.comp hS)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hi : Integrable (fun x:ℝ=>f x*(anchoredInteraction s ((x:ℂ)+(y:ℂ)*Complex.I)
      (starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I))).im) :=
    (f.continuous.mul (Complex.continuous_im.comp hI)).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have heq (x:ℝ) : f x*mixedLoopCollision s ((x:ℂ)+(y:ℂ)*Complex.I) =
      (f x*‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
        (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im)+
      (f x*(anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)*
        starRingEnd ℂ (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I))).im)-
      (f x*(anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im)+
      2*(f x*(anchoredInteraction s ((x:ℂ)+(y:ℂ)*Complex.I)
        (starRingEnd ℂ ((x:ℂ)+(y:ℂ)*Complex.I))).im) := by unfold mixedLoopCollision; ring
  simp_rw [heq]
  have hsum := integral_add ((hc.add hd).sub hl) (hi.const_mul 2)
  have hsub := integral_sub (hc.add hd) hl
  have hadd := integral_add hc hd
  dsimp only [Pi.add_apply,Pi.sub_apply] at hsum hsub hadd
  rw [hsum,hsub,hadd,integral_const_mul]
  ring

end PolynomialWigner
