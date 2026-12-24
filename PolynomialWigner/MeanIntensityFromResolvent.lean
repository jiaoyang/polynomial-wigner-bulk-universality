import PolynomialWigner.MeanCountingMeasure
import PolynomialWigner.StieltjesDensity

/-! A genuinely computed mean resolvent determines the complete counting intensity. -/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

/-- Except at the removable point `i`, the finite weighted intensity has the
literal Cauchy transform. The point is removed by continuity in the next file. -/
theorem weightedMeanCountingMeasure_stieltjes_of_mean
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hmean : ∀z : ℂ,0<z.im → Integrable (fun s=>anchoredNevanlinna s z) ν ∧
      (∫s,anchoredNevanlinna s z ∂ν)=Complex.I)
    {z : ℂ} (hz : 0<z.im) (hzi : z≠Complex.I) :
    (∫ x,((x:ℂ)-z)⁻¹ ∂weightedMeanCountingMeasure ν) = -(z+Complex.I)⁻¹ := by
  obtain ⟨hanchor,haI⟩ := hmean Complex.I (by simp)
  simp only [anchoredNevanlinna_I] at hanchor haI
  obtain ⟨hzint,hzmean⟩ := hmean z hz
  have hweight := integrable_nevanlinnaWeight_meanCountingMeasure ν hanchor.norm
  have hk := integral_bind_complex ν (fun s => s.val.1.measure)
    measurable_anchored_counting_measure (anchoredResolventKernel z)
    (continuous_anchoredResolventKernel hz.ne').measurable
    (integrable_anchoredResolventKernel _ hweight hz.ne')
    (fun s => integrable_anchoredResolventKernel _ s.integrable_weight hz.ne')
  have hmRe : (∫ s,s.val.2.re ∂ν)=0 := by
    simpa only [haI,Complex.I_re] using integral_re hanchor
  have hmIm : (∫ s,s.val.2.im ∂ν)=1 := by
    simpa only [haI,Complex.I_im] using integral_im hanchor
  have heq : Complex.I = (1+z^2)*(∫ s,∫ x,anchoredResolventKernel z x ∂s.val.1.measure ∂ν)+z := by
    rw [← hzmean]
    simp only [anchoredNevanlinna]
    have hire : Integrable (fun s : AnchoredCountingState => (s.val.2.re:ℂ)) ν := hanchor.re.ofReal
    have hiim : Integrable (fun s : AnchoredCountingState => (s.val.2.im:ℂ)) ν := hanchor.im.ofReal
    have hs := integral_add (hire.add (hiim.const_mul z)) (hk.1.const_mul (1+z^2))
    have ht := integral_add hire (hiim.const_mul z)
    dsimp only [Pi.add_apply] at hs ht
    rw [hs,ht,integral_const_mul,integral_const_mul,
      integral_complex_ofReal,integral_complex_ofReal,hmRe,hmIm]
    simp only [Complex.ofReal_zero,Complex.ofReal_one,zero_add,mul_one]
    ring
  have hp : z+Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
    linarith
  have hm : z-Complex.I ≠ 0 := sub_ne_zero.mpr hzi
  have hquad : 1+z^2 = (z-Complex.I)*(z+Complex.I) := by
    calc
      _ = z^2-Complex.I^2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  rw [integral_weightedMeanCountingMeasure_resolvent,meanCountingMeasure,hk.2]
  apply (mul_left_cancel₀ (mul_ne_zero hm hp))
  rw [← hquad]
  have hi2 : (1+z^2)*(-(z+Complex.I)⁻¹) = Complex.I-z := by
    rw [hquad]
    field_simp
    ring
  rw [hi2]
  linear_combination -heq

private lemma half_ball_im_bound (E : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (E:ℂ) (1/2:ℝ)) : |z.im| ≤ 1/2 := by
  have h := Complex.abs_im_le_norm (z-(E:ℂ))
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at h
  exact h.trans (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz)

private lemma cauchy_boundary_im (x : ℝ) :
    (-( (x:ℂ)+Complex.I)⁻¹).im / Real.pi = cauchyDensity x := by
  simp only [Complex.neg_im,Complex.inv_im,Complex.add_im,Complex.ofReal_im,
    Complex.I_im,zero_add,neg_div,neg_neg]
  rw [show Complex.normSq ((x:ℂ)+Complex.I)=1+x^2 by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,
      Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,one_pow]; ring]
  simp only [cauchyDensity,div_eq_mul_inv,one_mul]
  ring

/-- The finite weighted intensity measure is exactly the Cauchy density. -/
theorem weightedMeanCountingMeasure_eq_cauchy_of_mean
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hmean : ∀z : ℂ,0<z.im → Integrable (fun s=>anchoredNevanlinna s z) ν ∧
      (∫s,anchoredNevanlinna s z ∂ν)=Complex.I) :
    weightedMeanCountingMeasure ν = volume.withDensity (fun x => ENNReal.ofReal (cauchyDensity x)) := by
  have hi := (hmean Complex.I (by simp)).1
  simp only [anchoredNevanlinna_I] at hi
  letI : IsFiniteMeasure (weightedMeanCountingMeasure ν) :=
    isFiniteMeasure_weightedMeanCountingMeasure ν hi.norm
  have hlocal (E : ℝ) :
      (weightedMeanCountingMeasure ν).restrict (Metric.ball E (1/4:ℝ)) =
      (volume.withDensity (fun x => ENNReal.ofReal (cauchyDensity x))).restrict (Metric.ball E (1/4:ℝ)) := by
    have hcont : ContinuousOn (fun z : ℂ => -(z+Complex.I)⁻¹) (Metric.closedBall (E:ℂ) (1/2:ℝ)) := by
      apply ((continuousOn_id.add continuousOn_const).inv₀ ?_).neg
      intro z hz hzero
      have him := half_ball_im_bound E hz
      have h := congrArg Complex.im hzero
      simp only [Complex.add_im,Complex.I_im,Complex.zero_im,id_eq] at h
      linarith [(abs_le.mp him).1]
    have h := stieltjes_boundary_restrict_eq_withDensity (weightedMeanCountingMeasure ν)
      (E := E) (R := (1/2:ℝ)) (by norm_num) (fun z => -(z+Complex.I)⁻¹) hcont
      (fun z hz hp => weightedMeanCountingMeasure_stieltjes_of_mean ν hmean hp (by
        intro heq
        subst z
        have hi := half_ball_im_bound E hz
        norm_num at hi))
      cauchyDensity continuous_cauchyDensity.measurable (fun x _ => (cauchy_boundary_im x).symm)
    norm_num only [show (1/2:ℝ)/2=1/4 by norm_num] at h
    exact h
  have hcover : (⋃ n : ℤ,Metric.ball ((n:ℝ)/4) (1/4:ℝ)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨⌊4*x⌋,?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg]
    · linarith [Int.lt_floor_add_one (4*x)]
    · linarith [Int.floor_le (4*x)]
  exact Measure.ext_of_iUnion_eq_univ hcover (fun n => hlocal ((n:ℝ)/4))

/-- The genuine counting intensity has the article's normalization `1 / π`. -/
theorem meanCountingMeasure_eq_volume_div_pi_of_mean
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hmean : ∀z : ℂ,0<z.im → Integrable (fun s=>anchoredNevanlinna s z) ν ∧
      (∫s,anchoredNevanlinna s z ∂ν)=Complex.I) :
    meanCountingMeasure ν = ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℝ) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (nevanlinnaWeight x)
  have hf : Measurable f := continuous_nevanlinnaWeight.measurable.ennreal_ofReal
  have hf0 (x : ℝ) : f x ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr (by dsimp [nevanlinnaWeight]; positivity)
  have hft (x : ℝ) : f x ≠ ∞ := ENNReal.ofReal_ne_top
  have h := congrArg (fun m : Measure ℝ => m.withDensity (fun x => (f x)⁻¹))
    (weightedMeanCountingMeasure_eq_cauchy_of_mean ν hmean)
  change ((meanCountingMeasure ν).withDensity f).withDensity (fun x => (f x)⁻¹) = _ at h
  rw [withDensity_inv_same hf (Eventually.of_forall hf0) (Eventually.of_forall hft)] at h
  dsimp only at h
  rw [← withDensity_mul volume continuous_cauchyDensity.measurable.ennreal_ofReal hf.inv] at h
  have hprod : (fun x => ENNReal.ofReal (cauchyDensity x))*(fun x => (f x)⁻¹) =
      fun _ => ENNReal.ofReal Real.pi⁻¹ := by
    funext x
    change ENNReal.ofReal (Real.pi⁻¹*nevanlinnaWeight x)*(f x)⁻¹ = _
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),mul_assoc,
      show ENNReal.ofReal (nevanlinnaWeight x)=f x from rfl,
      ENNReal.mul_inv_cancel (hf0 x) (hft x),mul_one]
  rw [hprod,withDensity_const] at h
  exact h

/-- For every measurable set, the expected particle count is its Lebesgue
measure divided by π, with no boundedness restriction on the set. -/
theorem lintegral_count_eq_volume_div_pi_of_mean
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hmean : ∀z : ℂ,0<z.im → Integrable (fun s=>anchoredNevanlinna s z) ν ∧
      (∫s,anchoredNevanlinna s z ∂ν)=Complex.I)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ s,s.val.1.measure A ∂ν)=ENNReal.ofReal Real.pi⁻¹*volume A := by
  rw [← meanCountingMeasure_apply ν hA,meanCountingMeasure_eq_volume_div_pi_of_mean ν hmean]
  rfl

end PolynomialWigner
