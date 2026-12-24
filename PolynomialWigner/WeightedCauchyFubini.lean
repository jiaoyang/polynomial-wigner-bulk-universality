import PolynomialWigner.CubicCauchyRecovery

/-! Genuine finite-measure Fubini identities for cubic resolvent collisions. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1800000

theorem norm_weightedCauchyKernel_on_support (f : ℝ →C_c ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x a y : ℝ, 0 < y → y ≤ 1 → f x ≠ 0 →
      ‖weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a‖ ≤ B/y := by
  obtain ⟨B,hB,h⟩ := exists_scaled_weightedCauchyKernel_bound f
  refine ⟨B,hB,?_⟩
  intro x a y hy hy1 hx
  have hh := h x a y hy hy1 hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy] at hh
  exact (le_div_iff₀ hy).mpr (by nlinarith)

theorem integrable_weightedCauchyKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im ≠ 0) : Integrable (weightedCauchyKernel z) μ := by
  apply (integrable_const (‖z‖+(1+‖z‖^2)/|z.im|)).mono'
  · exact (continuous_const.add ((continuous_const (y:=1+z^2)).mul
      ((Complex.continuous_ofReal.sub continuous_const).inv₀ (fun a=>real_sub_ne_zero a hz)))).aestronglyMeasurable
  · exact Eventually.of_forall (norm_weightedCauchyKernel_le hz)

theorem integrable_weightedCauchyDerivative (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im ≠ 0) : Integrable (weightedCauchyDerivative z) μ := by
  apply (integrable_const ((‖z‖+(1+‖z‖^2)/|z.im|)/|z.im|)).mono'
  · exact ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.pow 2))).mul
      (((Complex.continuous_ofReal.sub continuous_const).inv₀ (fun a=>real_sub_ne_zero a hz)).pow 2)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro a
    rw [norm_weightedCauchyDerivative hz]
    calc
      _ ≤ |(weightedCauchyKernel z a).im|/|z.im| := by
        rw [←abs_div]
        exact le_abs_self _
      _ ≤ (‖z‖+(1+‖z‖^2)/|z.im|)/|z.im| :=
        div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans
          (norm_weightedCauchyKernel_le hz a)) (abs_nonneg _)

theorem integrable_weightedCauchyCubic_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    Integrable (fun p : ℝ×(ℝ×(ℝ×ℝ)) => f p.1 *
      (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.1 *
       conj (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2.1)).re *
       (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2.2).im)
      (volume.prod (μ.prod (μ.prod μ))) := by
  obtain ⟨B,hB,hb⟩ := norm_weightedCauchyKernel_on_support f
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ:=μ.prod (μ.prod μ)) ((B/y)^3))
  apply hi.mono' ?_ (Eventually.of_forall fun p=>?_)
  · have hz := (continuous_weightedCauchyKernel hy.ne')
    exact (((f.continuous.comp continuous_fst).mul
      (Complex.continuous_re.comp ((hz.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (Complex.continuous_conj.comp (hz.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))).mul
      (Complex.continuous_im.comp (hz.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).aestronglyMeasurable
  · dsimp only
    by_cases hx : f p.1=0
    · simp [hx]
    · rw [norm_mul,norm_mul]
      have hr : |(weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.1 *
        conj (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2.1)).re| ≤ (B/y)*(B/y) := (Complex.abs_re_le_norm (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.1 *
        conj (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2.1))).trans
        (by
          rw [norm_mul,Complex.norm_conj]
          exact mul_le_mul (hb _ _ _ hy hy1 hx)
            (hb _ _ _ hy hy1 hx) (norm_nonneg _) (div_nonneg hB hy.le))
      have him := (Complex.abs_im_le_norm (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2.2)).trans
        (hb _ _ _ hy hy1 hx)
      calc
        _ ≤ (‖f p.1‖*((B/y)*(B/y)))*(B/y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (norm_nonneg _)) him (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_self_nonneg _))
        _ = _ := by change ‖f p.1‖ * (B/y*(B/y)) * (B/y) = ‖f p.1‖*(B/y)^3; ring

theorem integrable_weightedCauchyDerivativePair_product (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    Integrable (fun p : ℝ×(ℝ×ℝ) => f p.1 *
      (weightedCauchyDerivative ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.1 *
       conj (weightedCauchyKernel ((p.1:ℂ)+(y:ℂ)*Complex.I) p.2.2)).im)
      (volume.prod (μ.prod μ)) := by
  obtain ⟨B,hB,hb⟩ := norm_weightedCauchyKernel_on_support f
  have hi := (f.continuous.integrable_of_hasCompactSupport (μ:=volume) f.hasCompactSupport).norm.mul_prod
    (integrable_const (μ:=μ.prod μ) ((B/y/y)*(B/y)))
  apply hi.mono' ?_ (Eventually.of_forall fun p=>?_)
  · exact ((f.continuous.comp continuous_fst).mul
      (Complex.continuous_im.comp (((continuous_weightedCauchyDerivative hy.ne').comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (Complex.continuous_conj.comp ((continuous_weightedCauchyKernel hy.ne').comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))))).aestronglyMeasurable
  · dsimp only
    by_cases hx : f p.1=0
    · simp [hx]
    · rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (Complex.abs_im_le_norm _).trans
      rw [norm_mul,Complex.norm_conj]
      apply mul_le_mul _ (hb _ _ _ hy hy1 hx) (norm_nonneg _) (by positivity)
      rw [norm_weightedCauchyDerivative (by simpa using hy.ne')]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      exact div_le_div_of_nonneg_right ((Complex.im_le_norm _).trans (hb _ _ _ hy hy1 hx)) hy.le

theorem integral_cubic_complex (μ : Measure ℝ) [IsFiniteMeasure μ]
    (R : ℝ → ℂ) (hR : Integrable R μ) :
    (∫abc : ℝ×(ℝ×ℝ), (R abc.1*conj (R abc.2.1)).re*(R abc.2.2).im ∂μ.prod (μ.prod μ)) =
      ‖∫a,R a ∂μ‖^2*(∫a,R a ∂μ).im := by
  have he : (fun abc : ℝ×(ℝ×ℝ) => (R abc.1*conj (R abc.2.1)).re*(R abc.2.2).im) =
      (fun abc => (R abc.1).re*((R abc.2.1).re*(R abc.2.2).im) +
        (R abc.1).im*((R abc.2.1).im*(R abc.2.2).im)) := by
    funext abc
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  have hi1 : Integrable (fun abc : ℝ×(ℝ×ℝ) => (R abc.1).re*((R abc.2.1).re*(R abc.2.2).im)) (μ.prod (μ.prod μ)) := hR.re.mul_prod (hR.re.mul_prod hR.im)
  have hi2 : Integrable (fun abc : ℝ×(ℝ×ℝ) => (R abc.1).im*((R abc.2.1).im*(R abc.2.2).im)) (μ.prod (μ.prod μ)) := hR.im.mul_prod (hR.im.mul_prod hR.im)
  rw [integral_add hi1 hi2]
  rw [integral_prod_mul (fun a=>(R a).re) (fun bc : ℝ×ℝ=>(R bc.1).re*(R bc.2).im),
    integral_prod_mul (fun a=>(R a).im) (fun bc : ℝ×ℝ=>(R bc.1).im*(R bc.2).im),
    integral_prod_mul (fun a=>(R a).re) (fun a=>(R a).im),
    integral_prod_mul (fun a=>(R a).im) (fun a=>(R a).im)]
  have hre : (∫a,(R a).re ∂μ)=(∫a,R a ∂μ).re := integral_re hR
  have him : (∫a,(R a).im ∂μ)=(∫a,R a ∂μ).im := integral_im hR
  rw [hre,him,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem integral_derivative_pair_complex (μ : Measure ℝ) [IsFiniteMeasure μ]
    (D R : ℝ → ℂ) (hD : Integrable D μ) (hR : Integrable R μ) :
    (∫ab : ℝ×ℝ,(D ab.1*conj (R ab.2)).im ∂μ.prod μ) =
      ((∫a,D a ∂μ)*conj (∫a,R a ∂μ)).im := by
  have he : (fun ab : ℝ×ℝ => (D ab.1*conj (R ab.2)).im) =
      (fun ab => (D ab.1).im*(R ab.2).re - (D ab.1).re*(R ab.2).im) := by
    funext ab
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  have hi1 : Integrable (fun ab : ℝ×ℝ => (D ab.1).im*(R ab.2).re) (μ.prod μ) := hD.im.mul_prod hR.re
  have hi2 : Integrable (fun ab : ℝ×ℝ => (D ab.1).re*(R ab.2).im) (μ.prod μ) := hD.re.mul_prod hR.im
  rw [integral_sub hi1 hi2]
  rw [integral_prod_mul (fun a=>(D a).im) (fun a=>(R a).re),
    integral_prod_mul (fun a=>(D a).re) (fun a=>(R a).im)]
  have hre : (∫a,(R a).re ∂μ)=(∫a,R a ∂μ).re := integral_re hR
  have him : (∫a,(R a).im ∂μ)=(∫a,R a ∂μ).im := integral_im hR
  have hde : (∫a,(D a).re ∂μ)=(∫a,D a ∂μ).re := integral_re hD
  have hdi : (∫a,(D a).im ∂μ)=(∫a,D a ∂μ).im := integral_im hD
  rw [hre,him,hde,hdi]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem weightedCauchyCubic_measure_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    (y^2*∫x,f x*‖∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ‖^2*
      (∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ).im) =
      ∫abc : ℝ×(ℝ×ℝ),weightedCauchyCubicIntegral f y abc.1 abc.2.1 abc.2.2 ∂μ.prod (μ.prod μ) := by
  have hi := integrable_weightedCauchyCubic_product μ f hy hy1
  calc
    _ = y^2*∫x,∫abc : ℝ×(ℝ×ℝ),f x*
        (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) abc.1*
         conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) abc.2.1)).re*
         (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) abc.2.2).im ∂μ.prod (μ.prod μ) := by
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp_rw [mul_assoc (f x),integral_const_mul]
      rw [integral_cubic_complex μ _ (integrable_weightedCauchyKernel μ (by simpa using hy.ne'))]
    _ = _ := by
      rw [integral_integral_swap hi,←integral_const_mul]
      rfl

theorem weightedCauchyDerivativePair_measure_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ →C_c ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    (y^2*∫x,f x*((∫a,weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ)*
      conj (∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ)).im) =
      ∫ab : ℝ×ℝ,weightedCauchyDerivativePairIntegral f y ab.1 ab.2 ∂μ.prod μ := by
  have hi := integrable_weightedCauchyDerivativePair_product μ f hy hy1
  calc
    _ = y^2*∫x,∫ab : ℝ×ℝ,f x*
        (weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) ab.1*
         conj (weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) ab.2)).im ∂μ.prod μ := by
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      rw [integral_const_mul,integral_derivative_pair_complex μ _ _
        (integrable_weightedCauchyDerivative μ (by simpa using hy.ne'))
        (integrable_weightedCauchyKernel μ (by simpa using hy.ne'))]
    _ = _ := by
      rw [integral_integral_swap hi,←integral_const_mul]
      rfl

theorem exists_weightedCauchyCubic_measure_bound (f : ℝ →C_c ℝ) :
    ∃C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖y^2*∫x,f x*‖∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ‖^2*
        (∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ).im‖ ≤ C*(μ Set.univ).toReal^3 := by
  obtain ⟨C,hC,hb⟩ := exists_weightedCauchyCubicIntegral_bound f
  refine ⟨C,hC,?_⟩
  intro μ hμ y hy hy1
  rw [weightedCauchyCubic_measure_eq μ f hy hy1]
  have h := norm_integral_le_of_norm_le_const (μ:=μ.prod (μ.prod μ))
    (Eventually.of_forall fun abc : ℝ×(ℝ×ℝ)=>hb y hy hy1 abc.1 abc.2.1 abc.2.2)
  convert h using 1
  rw [measureReal_def,show (Set.univ : Set (ℝ×(ℝ×ℝ)))=Set.univ×ˢSet.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod,ENNReal.toReal_mul,
    show (Set.univ : Set (ℝ×ℝ))=Set.univ×ˢSet.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod,ENNReal.toReal_mul]
  ring

theorem exists_weightedCauchyDerivativePair_measure_bound (f : ℝ →C_c ℝ) :
    ∃C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], ∀ y : ℝ, 0 < y → y ≤ 1 →
      ‖y^2*∫x,f x*((∫a,weightedCauchyDerivative ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ)*
        conj (∫a,weightedCauchyKernel ((x:ℂ)+(y:ℂ)*Complex.I) a ∂μ)).im‖ ≤ C*(μ Set.univ).toReal^2 := by
  obtain ⟨C,hC,hb⟩ := exists_weightedCauchyDerivativePairIntegral_bound f
  refine ⟨C,hC,?_⟩
  intro μ hμ y hy hy1
  rw [weightedCauchyDerivativePair_measure_eq μ f hy hy1]
  have h := norm_integral_le_of_norm_le_const (μ:=μ.prod μ)
    (Eventually.of_forall fun ab : ℝ×ℝ=>hb y hy hy1 ab.1 ab.2)
  convert h using 1
  rw [measureReal_def,show (Set.univ : Set (ℝ×ℝ))=Set.univ×ˢSet.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod,ENNReal.toReal_mul]
  ring

end PolynomialWigner
