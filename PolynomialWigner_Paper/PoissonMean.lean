import PolynomialWigner_Paper.MeanMeasure

noncomputable section
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45.Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

def iy (y : ℝ) := (y:ℂ)*Complex.I

def ker (y a : ℝ) := y / Complex.normSq ((a:ℂ) - iy y)

theorem kerMeas (y : ℝ) : Measurable (ker y) := by
  unfold ker
  fun_prop

theorem kerPos {y : ℝ} (hy : 0 < y) (a : ℝ) : 0 ≤ ker y a :=
  div_nonneg hy.le (Complex.normSq_nonneg _)

theorem kerVolume {y : ℝ} (hy : 0 < y) : ∫ x, ker y x = Real.pi := by
  have he : ker y = fun x : ℝ => y⁻¹ * (1+(y⁻¹*x)^2)⁻¹ := by
    ext x
    have he : Complex.normSq ((x:ℂ) - iy y) = x^2 + y^2 := by
      simp [iy,Complex.normSq_apply]
      ring
    rw [ker,he,←div_eq_mul_inv,div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  rw [he,integral_const_mul, Measure.integral_comp_mul_left
    (fun x:ℝ => (1+x^2)⁻¹) y⁻¹,integral_univ_inv_one_add_sq, inv_inv,
    abs_of_pos hy,smul_eq_mul,inv_mul_cancel_left₀ hy.ne']

def P (y : ℝ) (s : AnchoredCountingState) := ∫ a, ker y a ∂s.val.1.measure

theorem kerIntegrable {y : ℝ} (hy : 0 < y) (s : AnchoredCountingState) :
    Integrable (ker y) s.val.1.measure := by
  simpa only [ker,div_eq_mul_inv] using
    (integrable_poissonMass s (z:=iy y) (by simpa [iy] using hy.ne')).const_mul y

theorem kerMean {y : ℝ} (hy : 0 < y) :
    Integrable (ker y) (meanMeasure q hq) ∧
    ∫ x, ker y x ∂meanMeasure q hq = (factor q hq:ℝ)*Real.pi := by
  have e : ∫ x, ker y x ∂meanMeasure q hq = (factor q hq:ℝ)*Real.pi := by
    rw [factorEq,integral_smul_nnreal_measure,kerVolume hy]
    rfl
  refine ⟨?_,e⟩
  by_cases h : factor q hq = 0
  · simp [factorEq,h]
  by_contra h'
  rw [integral_undef h'] at e
  exact mul_ne_zero (by exact_mod_cast h) Real.pi_ne_zero e.symm

theorem poissonMean {y : ℝ} (hy : 0 < y) :
    Integrable (P y) (anchored q hq) ∧
    ∫ s, P y s ∂anchored q hq = (factor q hq:ℝ)*Real.pi := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (ker y x)
  let g : AnchoredCountingState → ℝ≥0∞ := fun s => ∫⁻ a, f a ∂s.val.1.measure
  have hf : Measurable f := (kerMeas y).ennreal_ofReal
  have hm : Measurable g :=
    (Measure.measurable_lintegral hf).comp (LocalCountingMeasure.measurable_measure.comp configMeas)
  have hg : (fun s => ENNReal.ofReal (P y s)) = g := by
    funext s
    exact ofReal_integral_eq_lintegral_ofReal (kerIntegrable hy s) (ae_of_all _ (kerPos hy))
  have hp : ∀ s, 0 ≤ P y s := fun s => integral_nonneg (kerPos hy)
  have hm' : Measurable (P y) := by
    rw [←hg] at hm
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (hp _)] using hm.ennreal_toReal
  have hi : ∫⁻ s, g s ∂anchored q hq = ENNReal.ofReal ((factor q hq:ℝ)*Real.pi) := by
    obtain ⟨h1,h2⟩ := kerMean q hq hy
    rw [←h2,ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (kerPos hy)),meanMeasure,
      Measure.lintegral_bind LocalCountingMeasure.measurable_measure.aemeasurable hf.aemeasurable]
    exact (lintegral_map ((Measure.measurable_lintegral hf).comp
      LocalCountingMeasure.measurable_measure) configMeas).symm
  rw [←hg] at hi
  refine ⟨⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr ?_⟩,?_⟩
  · rw [hi]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm'.aestronglyMeasurable,hi,
      ENNReal.toReal_ofReal (by positivity)]

#print axioms poissonMean
end PolynomialWigner.Paper45.Intensity
