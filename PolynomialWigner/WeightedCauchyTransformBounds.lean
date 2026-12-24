import PolynomialWigner.WeightedCauchyFubini

/-! Compact integrated bounds for the actual transform of any finite positive
measure. These control the real-anchor terms in cubic collision recovery. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1000000

def weightedCauchyTransform (μ : Measure ℝ) (z : ℂ) : ℂ := ∫a,weightedCauchyKernel z a ∂μ

def weightedCauchyTransformDerivative (μ : Measure ℝ) (z : ℂ) : ℂ := ∫a,weightedCauchyDerivative z a ∂μ

 theorem weightedCauchyTransform_im (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im≠0) :
    (weightedCauchyTransform μ z).im=∫a,(weightedCauchyKernel z a).im ∂μ :=
  (integral_im (integrable_weightedCauchyKernel μ hz)).symm

 theorem weightedCauchyTransform_im_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0<z.im) : 0≤(weightedCauchyTransform μ z).im := by
  rw [weightedCauchyTransform_im μ hz.ne']
  exact integral_nonneg (weightedCauchyKernel_im_nonneg hz.le)

 theorem norm_weightedCauchyTransformDerivative_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : 0<z.im) :
    ‖weightedCauchyTransformDerivative μ z‖≤(weightedCauchyTransform μ z).im/z.im := by
  calc
    _≤∫a,‖weightedCauchyDerivative z a‖ ∂μ := norm_integral_le_integral_norm _
    _=(∫a,(weightedCauchyKernel z a).im ∂μ)/z.im := by
      simp_rw [norm_weightedCauchyDerivative hz.ne']
      rw [integral_div]
    _=_ := by rw [weightedCauchyTransform_im μ hz.ne']

 theorem exists_scaled_weightedCauchyTransform_bound (f : ℝ →C_c ℝ) :
    ∃B:ℝ,0≤B ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀x y:ℝ,
      0<y → y≤1 → f x≠0 →
      y*‖weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)‖≤B*(μ Set.univ).toReal := by
  obtain ⟨B,hB,hb⟩ := norm_weightedCauchyKernel_on_support f
  refine ⟨B,hB,?_⟩
  intro μ hμ x y hy hy1 hx
  letI := hμ
  have h := norm_integral_le_of_norm_le_const (μ:=μ)
    (f:=weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I))
    (Eventually.of_forall fun a=>hb x a y hy hy1 hx)
  change ‖weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)‖≤_ at h
  calc
    _≤y*((B/y)*(μ Set.univ).toReal) := mul_le_mul_of_nonneg_left h hy.le
    _=_ := by field_simp

 theorem integrable_weightedCauchy_im_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (fun p : ℝ×ℝ=>‖f p.1‖*(weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2).im)
      (volume.prod μ) := by
  obtain ⟨B,hB,hb⟩ := norm_weightedCauchyKernel_on_support f
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ:=μ) (B/y))
  apply hi.mono' ?_ (Eventually.of_forall fun p=>?_)
  · exact ((f.continuous.norm.comp continuous_fst).mul
      (Complex.continuous_im.comp (continuous_weightedCauchyKernel hy.ne'))).aestronglyMeasurable
  · dsimp only
    by_cases hx : f p.1=0
    · simp [hx]
    · rw [norm_mul,norm_norm]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hb _ _ _ hy hy1 hx))
        (norm_nonneg _)

 theorem integrable_weightedCauchyTransform_im_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0<y) (hy1 : y≤1) :
    Integrable (fun x=>‖f x‖*(weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im) := by
  have h := (integrable_weightedCauchy_im_pairing μ f hy hy1).integral_prod_left
  have he (x:ℝ) := weightedCauchyTransform_im μ (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne')
  simpa only [integral_const_mul,←he] using h

 theorem exists_weightedCauchyTransform_im_integral_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀y:ℝ,0<y → y≤1 →
      (∫x,‖f x‖*(weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im)≤C*(μ Set.univ).toReal := by
  obtain ⟨C,hC,hb⟩ := exists_weightedCauchyKernel_im_integral_bound f
  refine ⟨C,hC,?_⟩
  intro μ hμ y hy hy1
  letI := hμ
  have hi := integrable_weightedCauchy_im_pairing μ f hy hy1
  have he := integral_integral_swap (μ:=volume) (ν:=μ)
    (f:=fun x a=>‖f x‖*(weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a).im) hi
  have him (x:ℝ) := weightedCauchyTransform_im μ (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne')
  simp only [integral_const_mul,←him] at he
  rw [he]
  calc
    _≤∫a,C ∂μ := integral_mono hi.integral_prod_right (integrable_const C)
      (fun a=>hb y hy hy1 a)
    _=_ := by simp [integral_const,smul_eq_mul,mul_comm,measureReal_def]

end PolynomialWigner
