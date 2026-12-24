import PolynomialWigner.WeightedCauchyTransformBounds
import PolynomialWigner.WeightedAnchoredCauchy

/-! Real constants do not contribute to the scaled cubic or derivative-pair
collision limits. All estimates are proved for genuine finite-measure Cauchy
transforms and then apply to the actual anchored function. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1200000

 theorem real_shift_cubic_difference (c : ℝ) (T : ℂ) :
    (((c:ℂ)+T)*conj ((c:ℂ)+T)).re*((c:ℂ)+T).im-(T*conj T).re*T.im=
      (2*c*T.re+c^2)*T.im := by simp [Complex.mul_re,Complex.mul_im];ring

 theorem real_shift_pair_difference (c : ℝ) (T D : ℂ) :
    (D*conj ((c:ℂ)+T)).im-(D*conj T).im=c*D.im := by
  simp [Complex.mul_im];ring

 theorem abs_real_shift_cubic_difference_le (c : ℝ) (T : ℂ) (hT : 0≤T.im) :
    |(((c:ℂ)+T)*conj ((c:ℂ)+T)).re*((c:ℂ)+T).im-(T*conj T).re*T.im|≤
      (2*|c| *‖T‖+c^2)*T.im := by
  rw [real_shift_cubic_difference,abs_mul,abs_of_nonneg hT]
  apply mul_le_mul_of_nonneg_right _ hT
  calc
    _≤|2*c*T.re|+|c^2| := abs_add_le _ _
    _=2*|c| *|T.re|+c^2 := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg c)]
    _≤_ := add_le_add_right (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)) _

 theorem abs_real_shift_pair_difference_le (c : ℝ) (T D : ℂ) :
    |(D*conj ((c:ℂ)+T)).im-(D*conj T).im|≤|c| *‖D‖ := by
  rw [real_shift_pair_difference,abs_mul]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)

 theorem weightedCauchyTransform_aestronglyMeasurable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : y≠0) :
    AEStronglyMeasurable (fun x:ℝ=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)) volume :=
  (continuous_weightedCauchyKernel hy).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

 theorem weightedCauchyTransformDerivative_aestronglyMeasurable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : y≠0) :
    AEStronglyMeasurable (fun x:ℝ=>weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)) volume :=
  (continuous_weightedCauchyDerivative hy).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

 theorem real_shift_cubic_integral_bound (f : ℝ →C_c ℝ) :
    ∃B C:ℝ,0≤B ∧ 0≤C ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀c y:ℝ,0<y → y≤1 →
      let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
      Integrable (fun x=>f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*((c:ℂ)+T x).im-
        (T x*conj (T x)).re*(T x).im)) ∧
      ‖y^2*∫x,f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*((c:ℂ)+T x).im-
        (T x*conj (T x)).re*(T x).im)‖≤
        y*(2*|c| *B*C*(μ Set.univ).toReal^2)+y^2*(c^2*C*(μ Set.univ).toReal) := by
  obtain ⟨B,hB,hb⟩ := exists_scaled_weightedCauchyTransform_bound f
  obtain ⟨C,hC,hc⟩ := exists_weightedCauchyTransform_im_integral_bound f
  refine ⟨B,C,hB,hC,?_⟩
  intro μ hμ c y hy hy1
  letI := hμ
  dsimp only
  let T := fun x:ℝ=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
  let m := (μ Set.univ).toReal
  let A := 2*|c| *(B*m/y)+c^2
  have hA : 0≤A := by dsimp [A,m];positivity
  have him (x : ℝ) : 0≤(T x).im := weightedCauchyTransform_im_nonneg μ (by simpa using hy)
  have ht : AEStronglyMeasurable T volume := weightedCauchyTransform_aestronglyMeasurable μ hy.ne'
  have hm : AEStronglyMeasurable (fun x=>f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*
      ((c:ℂ)+T x).im-(T x*conj (T x)).re*(T x).im)) volume := by
    simp_rw [real_shift_cubic_difference]
    exact f.continuous.aestronglyMeasurable.mul
      (((Complex.continuous_re.comp_aestronglyMeasurable ht).const_mul (2*c)).add
        aestronglyMeasurable_const |>.mul (Complex.continuous_im.comp_aestronglyMeasurable ht))
  have hi := integrable_weightedCauchyTransform_im_pairing μ f hy hy1
  have hpoint (x:ℝ) :
      ‖f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*((c:ℂ)+T x).im-
        (T x*conj (T x)).re*(T x).im)‖≤A*(‖f x‖*(T x).im) := by
    by_cases hx : f x=0
    · simp [hx]
    · have htx : ‖T x‖≤B*m/y := (le_div_iff₀ hy).mpr (by
        simpa [T,m,mul_comm y] using hb μ hμ x y hy hy1 hx)
      rw [norm_mul,Real.norm_eq_abs]
      have hh := abs_real_shift_cubic_difference_le c (T x) (him x)
      calc
        _≤‖f x‖*((2*|c| *‖T x‖+c^2)*(T x).im) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _≤‖f x‖*(A*(T x).im) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (add_le_add_right
            (mul_le_mul_of_nonneg_left htx (by positivity)) _) (him x)) (norm_nonneg _)
        _=_ := by simp only [Real.norm_eq_abs];ring
  have hfi := (hi.const_mul A).mono' hm (Eventually.of_forall hpoint)
  refine ⟨hfi,?_⟩
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)]
  calc
    _≤y^2*(∫x,A*(‖f x‖*(T x).im)) := mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (integral_mono hfi.norm (hi.const_mul A) hpoint)) (sq_nonneg y)
    _=y^2*(A*(∫x,‖f x‖*(T x).im)) := by rw [integral_const_mul]
    _≤y^2*(A*(C*m)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hc μ hμ y hy hy1) hA) (sq_nonneg y)
    _=_ := by dsimp [A,m];field_simp;ring

 theorem real_shift_pair_integral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀c y:ℝ,0<y → y≤1 →
      let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
      let D := fun x=>weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)
      Integrable (fun x=>f x*((D x*conj ((c:ℂ)+T x)).im-(D x*conj (T x)).im)) ∧
      ‖y^2*∫x,f x*((D x*conj ((c:ℂ)+T x)).im-(D x*conj (T x)).im)‖≤
        y*(|c| *C*(μ Set.univ).toReal) := by
  obtain ⟨C,hC,hc⟩ := exists_weightedCauchyTransform_im_integral_bound f
  refine ⟨C,hC,?_⟩
  intro μ hμ c y hy hy1
  letI := hμ
  dsimp only
  let T := fun x:ℝ=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
  let D := fun x:ℝ=>weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)
  have ht : AEStronglyMeasurable T volume := weightedCauchyTransform_aestronglyMeasurable μ hy.ne'
  have hd : AEStronglyMeasurable D volume := weightedCauchyTransformDerivative_aestronglyMeasurable μ hy.ne'
  have hm : AEStronglyMeasurable (fun x=>f x*((D x*conj ((c:ℂ)+T x)).im-
      (D x*conj (T x)).im)) volume := by
    simp_rw [real_shift_pair_difference]
    exact f.continuous.aestronglyMeasurable.mul
      ((Complex.continuous_im.comp_aestronglyMeasurable hd).const_mul c)
  have hi := integrable_weightedCauchyTransform_im_pairing μ f hy hy1
  have hpoint (x:ℝ) : ‖f x*((D x*conj ((c:ℂ)+T x)).im-(D x*conj (T x)).im)‖≤
      (|c| /y)*(‖f x‖*(T x).im) := by
    rw [norm_mul,Real.norm_eq_abs]
    calc
      _≤‖f x‖*(|c| *‖D x‖) := mul_le_mul_of_nonneg_left
        (abs_real_shift_pair_difference_le c (T x) (D x)) (norm_nonneg _)
      _≤‖f x‖*(|c| *((T x).im/y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by simpa [T,D] using
          norm_weightedCauchyTransformDerivative_le μ (by simpa using hy : 0<((x:ℂ)+(y:ℂ)*Complex.I).im))
          (abs_nonneg c)) (norm_nonneg _)
      _=_ := by simp only [Real.norm_eq_abs];ring
  have hfi := (hi.const_mul (|c| /y)).mono' hm (Eventually.of_forall hpoint)
  refine ⟨hfi,?_⟩
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)]
  calc
    _≤y^2*(∫x,(|c| /y)*(‖f x‖*(T x).im)) := mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans (integral_mono hfi.norm (hi.const_mul (|c| /y)) hpoint)) (sq_nonneg y)
    _=y^2*((|c| /y)*(∫x,‖f x‖*(T x).im)) := by rw [integral_const_mul]
    _≤y^2*((|c| /y)*(C*(μ Set.univ).toReal)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hc μ hμ y hy hy1) (by positivity)) (sq_nonneg y)
    _=_ := by field_simp;ring


 theorem tendsto_real_shift_cubic_error (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) (c : ℝ) :
    Tendsto (fun n:ℕ=>let y := atomRecoveryHeight n
      let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
      y^2*∫x,f x*((((c:ℂ)+T x)*conj ((c:ℂ)+T x)).re*((c:ℂ)+T x).im-
        (T x*conj (T x)).re*(T x).im)) atTop (𝓝 0) := by
  obtain ⟨B,C,hB,hC,h⟩ := real_shift_cubic_integral_bound f
  apply squeeze_zero_norm (fun n=>(h μ inferInstance c _
    (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).2)
  simpa using (tendsto_atomRecoveryHeight.mul_const (2*|c| *B*C*(μ Set.univ).toReal^2)).add
    ((tendsto_atomRecoveryHeight.pow 2).mul_const (c^2*C*(μ Set.univ).toReal))

 theorem tendsto_real_shift_pair_error (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) (c : ℝ) :
    Tendsto (fun n:ℕ=>let y := atomRecoveryHeight n
      let T := fun x=>weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)
      let D := fun x=>weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)
      y^2*∫x,f x*((D x*conj ((c:ℂ)+T x)).im-(D x*conj (T x)).im)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := real_shift_pair_integral_bound f
  apply squeeze_zero_norm (fun n=>(h μ inferInstance c _
    (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).2)
  simpa using tendsto_atomRecoveryHeight.mul_const (|c| *C*(μ Set.univ).toReal)

 theorem tendsto_anchored_cubic_shift_error (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>let y := atomRecoveryHeight n
      let T := fun x=>weightedCauchyTransform (weightedCountingStateMeasure s) ((x:ℂ)+(y:ℂ)*Complex.I)
      let S := fun x=>anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)
      y^2*∫x,f x*((S x*conj (S x)).re*(S x).im-(T x*conj (T x)).re*(T x).im))
      atTop (𝓝 0) := by
  convert tendsto_real_shift_cubic_error (weightedCountingStateMeasure s) f s.val.2.re using 1
  ext n
  dsimp only
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by
    dsimp only
    rw [anchoredNevanlinna_eq_real_add_weightedCauchy s hs
      (by simpa using (atomRecoveryHeight_pos n).ne')]
    rfl)

 theorem tendsto_anchored_pair_shift_error (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>let y := atomRecoveryHeight n
      let T := fun x=>weightedCauchyTransform (weightedCountingStateMeasure s) ((x:ℂ)+(y:ℂ)*Complex.I)
      let S := fun x=>anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)
      let D := fun x=>anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)
      y^2*∫x,f x*((D x*conj (S x)).im-(D x*conj (T x)).im)) atTop (𝓝 0) := by
  convert tendsto_real_shift_pair_error (weightedCountingStateMeasure s) f s.val.2.re using 1
  ext n
  dsimp only
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x=>by
    dsimp only
    rw [anchoredNevanlinna_eq_real_add_weightedCauchy s hs
      (by simpa using (atomRecoveryHeight_pos n).ne'),anchoredDerivative_eq_weightedCauchy_of_zero s hs
      (by simpa using (atomRecoveryHeight_pos n).ne')]
    rfl)

end PolynomialWigner
