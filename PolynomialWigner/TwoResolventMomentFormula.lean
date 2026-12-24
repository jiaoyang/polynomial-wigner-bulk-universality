import PolynomialWigner.CauchyRatioMoments

/-! Explicit second resolvent moments of the actual beta-two hierarchy law.
The formula is obtained by differentiating its proved two-ratio determinant. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
open CMS
set_option maxHeartbeats 1600000

def twoRatioDiagonalExponential (η : Fin 2 → Bool) (u v : Point 2) : ℂ :=
  ∏j,Complex.exp (-signValue (η j)*(u j-v j)*Complex.I)

def twoRatioCrossExponential (η : Fin 2 → Bool) (u v : Point 2) : ℂ :=
  Complex.exp (-signValue (η 1)*(u 0-v 1)*Complex.I) *
    Complex.exp (-signValue (η 0)*(u 1-v 0)*Complex.I)

def twoRatioRemainder (η : Fin 2 → Bool) (u v : Point 2) : ℂ :=
  (twoRatioDiagonalExponential η u v-twoRatioCrossExponential η u v) /
    Matrix.det (polynomialCauchyMatrix u v)

theorem polynomialCauchyRatio_two_decomposition (η : Fin 2 → Bool) (u v : Point 2)
    (hdet : Matrix.det (polynomialCauchyMatrix u v) ≠ 0) :
    polynomialCauchyRatio η u v = twoRatioDiagonalExponential η u v +
      twoRatioRemainder η u v * ∏j,(u j-v j) := by
  simp only [polynomialCauchyRatio,twoRatioRemainder,twoRatioDiagonalExponential,
    twoRatioCrossExponential,Fin.prod_univ_two]
  field_simp [hdet]
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [Matrix.det_fin_two,exponentialCauchyMatrix,polynomialCauchyMatrix,
    h0,h1,Finset.prod_singleton]
  ring

theorem analyticAt_twoRatioDiagonalExponential (η : Fin 2 → Bool) (u v : Point 2) :
    AnalyticAt ℂ (fun t => twoRatioDiagonalExponential η t v) u :=
  Finset.analyticAt_prod _ (fun j _ =>
    ((analyticAt_const.mul ((analyticAt_coord u j).sub analyticAt_const)).mul analyticAt_const).cexp)

theorem analyticAt_twoRatioCrossExponential (η : Fin 2 → Bool) (u v : Point 2) :
    AnalyticAt ℂ (fun t => twoRatioCrossExponential η t v) u :=
  (((analyticAt_const.mul ((analyticAt_coord u 0).sub analyticAt_const)).mul analyticAt_const).cexp).mul
    (((analyticAt_const.mul ((analyticAt_coord u 1).sub analyticAt_const)).mul analyticAt_const).cexp)

theorem analyticAt_twoRatioRemainder (η : Fin 2 → Bool) (u v : Point 2)
    (hdet : Matrix.det (polynomialCauchyMatrix u v) ≠ 0) :
    AnalyticAt ℂ (fun t => twoRatioRemainder η t v) u :=
  ((analyticAt_twoRatioDiagonalExponential η u v).sub
    (analyticAt_twoRatioCrossExponential η u v)).div
      (analyticAt_polynomialCauchyDeterminant_numerator u v) hdet

theorem iteratedFDeriv_twoRatioDiagonalExponential (η : Fin 2 → Bool) (v : Point 2) :
    iteratedFDeriv ℂ 2 (fun u => twoRatioDiagonalExponential η u v) v
      (fun i => Pi.single i 1) = -signValue (η 0)*signValue (η 1) := by
  unfold twoRatioDiagonalExponential
  have hf (j : Fin 2) : Differentiable ℂ
      (fun t : ℂ => Complex.exp (-signValue (η j)*(t-v j)*Complex.I)) := by fun_prop
  rw [iteratedFDeriv_separated_product _ hf]
  have hd (j : Fin 2) :
      deriv (fun t : ℂ => Complex.exp (-signValue (η j)*(t-v j)*Complex.I)) (v j) =
        -signValue (η j)*Complex.I := by
    have h := (((hasDerivAt_id (v j)).sub_const (v j)).const_mul
      (-signValue (η j))).mul_const Complex.I
    simpa using h.cexp.deriv
  simp only [hd,Fin.prod_univ_two]
  linear_combination signValue (η 0)*signValue (η 1)*Complex.I_sq

theorem twoRatioRemainder_self (η : Fin 2 → Bool) (v : Point 2) :
    twoRatioRemainder η v v =
      (Complex.exp (Complex.I*(signValue (η 0)-signValue (η 1))*(v 0-v 1))-1)/(v 0-v 1)^2 := by
  simp only [twoRatioRemainder,twoRatioDiagonalExponential,twoRatioCrossExponential,
    Fin.prod_univ_two,sub_self,mul_zero,zero_mul,Complex.exp_zero,mul_one,← Complex.exp_add]
  have hex : -signValue (η 1)*(v 0-v 1)*Complex.I+
      -signValue (η 0)*(v 1-v 0)*Complex.I =
      Complex.I*(signValue (η 0)-signValue (η 1))*(v 0-v 1) := by ring
  rw [hex]
  have hden : Matrix.det (polynomialCauchyMatrix v v) = -(v 0-v 1)^2 := by
    have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    simp only [Matrix.det_fin_two,polynomialCauchyMatrix,h0,h1,Finset.prod_singleton]
    ring
  rw [hden,div_neg]
  ring

/-- The genuine mixed second moment, including its opposite-half-plane
correction, is an explicit analytic function of the two spectral parameters. -/
theorem cauchyRatioMoment_two_formula (η : Fin 2 → Bool) (v : Point 2)
    (hv : Function.Injective v) :
    cauchyRatioMoment η v = -signValue (η 0)*signValue (η 1) +
      (Complex.exp (Complex.I*(signValue (η 0)-signValue (η 1))*(v 0-v 1))-1)/(v 0-v 1)^2 := by
  let U : Set (Point 2) := {u | Matrix.det (polynomialCauchyMatrix u v) ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    (continuous_iff_continuousAt.mpr (fun u =>
      (analyticAt_polynomialCauchyDeterminant_numerator u v).continuousAt))
  have hvin : v ∈ U := polynomialCauchyMatrix_self_det_ne_zero v hv
  have hH : AnalyticOnNhd ℂ (fun u => twoRatioRemainder η u v) U :=
    fun u hu => analyticAt_twoRatioRemainder η u v hu
  have hprod : AnalyticAt ℂ (fun u => twoRatioRemainder η u v*∏j,(u j-v j)) v :=
    (hH v hvin).mul (Finset.analyticAt_prod _ (fun j _ =>
      (analyticAt_coord v j).sub analyticAt_const))
  have heq : (fun u => polynomialCauchyRatio η u v) =ᶠ[nhds v]
      (fun u => twoRatioDiagonalExponential η u v+twoRatioRemainder η u v*∏j,(u j-v j)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hvin)
      (fun u hu => polynomialCauchyRatio_two_decomposition η u v hu)
  have heq' : (fun u => polynomialCauchyRatio η u v) =ᶠ[𝓝[Set.univ] v]
      (fun u => twoRatioDiagonalExponential η u v+twoRatioRemainder η u v*∏j,(u j-v j)) := by
    simpa using heq
  have hd := heq'.iteratedFDerivWithin_eq (𝕜 := ℂ) heq.eq_of_nhds 2
  simp only [iteratedFDerivWithin_univ] at hd
  unfold cauchyRatioMoment
  rw [hd,iteratedFDeriv_add_apply' (analyticAt_twoRatioDiagonalExponential η v v).contDiffAt
    hprod.contDiffAt]
  simp only [ContinuousMultilinearMap.add_apply]
  rw [iteratedFDeriv_twoRatioDiagonalExponential,
    iteratedFDeriv_vanishing_product hU _ hH v hvin,twoRatioRemainder_self]
  norm_num

theorem cauchyRatioMoment_conjugate_pair (z : ℂ) (hz : z.im ≠ 0) :
    cauchyRatioMoment ![true,false] ![z,starRingEnd ℂ z] =
      ((1+(1-Real.exp (-4*z.im))/(4*z.im^2) : ℝ) : ℂ) := by
  have hv : Function.Injective (![z,starRingEnd ℂ z] : Point 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have hh := congrArg Complex.im hij
      simp at hh
      exact False.elim (hz (by linarith))
  rw [cauchyRatioMoment_two_formula _ _ hv]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,signValue_true,signValue_false]
  have hdiff : z-starRingEnd ℂ z = (2*z.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp <;> ring
  rw [hdiff]
  have hex : Complex.I*(1-(-1))*((2*z.im:ℂ)*Complex.I) = ((-4*z.im:ℝ):ℂ) := by
    push_cast
    linear_combination (4*z.im:ℂ)*Complex.I_sq
  rw [hex,← Complex.ofReal_exp]
  push_cast
  have hi : ((2*z.im:ℂ)*Complex.I)^2 = -4*(z.im:ℂ)^2 := by
    rw [mul_pow,Complex.I_sq]
    ring
  rw [hi]
  ring

/-- The exact opposite-half-plane second moment, with its diagonal singularity. -/
theorem integral_anchoredNevanlinna_norm_sq
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun s => ‖anchoredNevanlinna s z‖^2) ν ∧
      (∫s,‖anchoredNevanlinna s z‖^2 ∂ν) = 1+(1-Real.exp (-4*z.im))/(4*z.im^2) := by
  let v : Point 2 := ![z,starRingEnd ℂ z]
  have hv : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have hi := congrArg Complex.im hij
      simp [v] at hi
      linarith
  have hhalf : ∀j : Fin 2, if (![true,false] : Fin 2 → Bool) j then 0<(v j).im else (v j).im<0 := by
    intro j
    fin_cases j <;> simp [v,hz]
  obtain ⟨hInt,hEq⟩ := integral_resolvent_product_two ν hh ha he ![true,false] v hv hhalf
  have hprod (s : AnchoredCountingState) : (∏j,anchoredNevanlinna s (v j)) =
      ((‖anchoredNevanlinna s z‖^2 : ℝ) : ℂ) := by
    simp only [v,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      anchoredNevanlinna_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [hprod] at hInt hEq
  have hi : Integrable (fun s => ‖anchoredNevanlinna s z‖^2) ν := by
    simpa only [Complex.ofReal_re] using hInt.re
  refine ⟨hi,?_⟩
  rw [integral_complex_ofReal,cauchyRatioMoment_conjugate_pair z hz.ne'] at hEq
  exact Complex.ofReal_injective hEq

theorem integral_anchoredNevanlinna_sq
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun s => anchoredNevanlinna s z^2) ν ∧
      (∫s,anchoredNevanlinna s z^2 ∂ν) = -1 := by
  obtain ⟨hi,he⟩ := hh 0 z hz (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simp only [anchoredLoopIntegrand,Beta.value,sub_self,zero_div,zero_mul,zero_add,
    Fin.prod_univ_zero,Fin.sum_univ_zero,mul_one,mul_zero,add_zero] at hi he
  have hsq : Integrable (fun s => anchoredNevanlinna s z^2) ν := by
    convert hi.sub (integrable_const (1:ℂ)) using 1
    funext s
    simp
  rw [integral_add hsq (integrable_const 1)] at he
  have he' : (∫s,anchoredNevanlinna s z^2 ∂ν)+1=0 := by simpa using he
  exact ⟨hsq,by linear_combination he'⟩

/-- The precise Poisson-square mean needed to recover squared atom masses. -/
theorem integral_anchoredNevanlinna_im_sq
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0 < a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun s => (anchoredNevanlinna s z).im^2) ν ∧
      (∫s,(anchoredNevanlinna s z).im^2 ∂ν) = 1+(1-Real.exp (-4*z.im))/(8*z.im^2) := by
  obtain ⟨hn,hne⟩ := integral_anchoredNevanlinna_norm_sq ν hh ha he hz
  obtain ⟨hs,hse⟩ := integral_anchoredNevanlinna_sq ν hh hz.ne'
  have hid (w : ℂ) : w.im^2=(‖w‖^2-(w^2).re)/2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [pow_two,Complex.mul_re]
    ring
  have hfun : (fun s : AnchoredCountingState => (anchoredNevanlinna s z).im^2) =
      fun s => (‖anchoredNevanlinna s z‖^2-(anchoredNevanlinna s z^2).re)/2 :=
    funext (fun s => hid _)
  rw [hfun]
  have hsre : Integrable (fun s => (anchoredNevanlinna s z^2).re) ν := hs.re
  have hmeanre : (∫s,(anchoredNevanlinna s z^2).re ∂ν)=(-1:ℝ) := by
    simpa only [hse,Complex.neg_re,Complex.one_re] using integral_re hs
  refine ⟨(hn.sub hsre).div_const 2,?_⟩
  rw [integral_div,integral_sub hn hsre,hne,hmeanre]
  ring

end PolynomialWigner
