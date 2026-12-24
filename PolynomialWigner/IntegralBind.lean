import PolynomialWigner.CountingEvaluation
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Bochner Fubini for a measurable family of measures, proved from the Giry
monad's nonnegative integral identity. No uniform kernel-mass bound is needed. -/
noncomputable section
open scoped ENNReal
open MeasureTheory
namespace PolynomialWigner

 theorem integral_bind_real {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (K : Ω → Measure X) (hK : Measurable K)
    (f : X → ℝ) (hf : Measurable f) (hi : Integrable f (μ.bind K))
    (hfi : ∀ s,Integrable f (K s)) :
    Integrable (fun s => ∫ x,f x ∂K s) μ ∧
      (∫ x,f x ∂μ.bind K) = ∫ s,∫ x,f x ∂K s ∂μ := by
  let A : Ω → ℝ≥0∞ := fun s => ∫⁻ x,ENNReal.ofReal (f x) ∂K s
  let B : Ω → ℝ≥0∞ := fun s => ∫⁻ x,ENNReal.ofReal (-f x) ∂K s
  have hA : Measurable A := (Measure.measurable_lintegral hf.ennreal_ofReal).comp hK
  have hB : Measurable B := (Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp hK
  have hAn : (∫⁻ s,A s ∂μ) ≠ ∞ := by
    rw [show (∫⁻ s,A s ∂μ) = ∫⁻ x,ENNReal.ofReal (f x) ∂μ.bind K from
      (Measure.lintegral_bind hK.aemeasurable hf.ennreal_ofReal.aemeasurable).symm]
    exact hi.lintegral_lt_top.ne
  have hBn : (∫⁻ s,B s ∂μ) ≠ ∞ := by
    rw [show (∫⁻ s,B s ∂μ) = ∫⁻ x,ENNReal.ofReal (-f x) ∂μ.bind K from
      (Measure.lintegral_bind hK.aemeasurable hf.neg.ennreal_ofReal.aemeasurable).symm]
    exact hi.neg.lintegral_lt_top.ne
  have hAi := integrable_toReal_of_lintegral_ne_top hA.aemeasurable hAn
  have hBi := integrable_toReal_of_lintegral_ne_top hB.aemeasurable hBn
  have heq : (fun s => ∫ x,f x ∂K s) = fun s => (A s).toReal-(B s).toReal := by
    funext s
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hfi s)
  constructor
  · rw [heq]
    exact hAi.sub hBi
  · rw [heq,integral_sub hAi hBi,
      integral_toReal hA.aemeasurable (Filter.Eventually.of_forall (fun s => (hfi s).lintegral_lt_top)),
      integral_toReal hB.aemeasurable (Filter.Eventually.of_forall (fun s => (hfi s).neg.lintegral_lt_top))]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
      Measure.lintegral_bind hK.aemeasurable hf.ennreal_ofReal.aemeasurable,
      Measure.lintegral_bind hK.aemeasurable hf.neg.ennreal_ofReal.aemeasurable]

 theorem integral_bind_complex {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (K : Ω → Measure X) (hK : Measurable K)
    (f : X → ℂ) (hf : Measurable f) (hi : Integrable f (μ.bind K))
    (hfi : ∀ s,Integrable f (K s)) :
    Integrable (fun s => ∫ x,f x ∂K s) μ ∧
      (∫ x,f x ∂μ.bind K) = ∫ s,∫ x,f x ∂K s ∂μ := by
  have hR := integral_bind_real μ K hK (fun x => (f x).re) (Complex.measurable_re.comp hf) hi.re (fun s => (hfi s).re)
  have hI := integral_bind_real μ K hK (fun x => (f x).im) (Complex.measurable_im.comp hf) hi.im (fun s => (hfi s).im)
  have hre : (fun s => ∫ x,(f x).re ∂K s) = fun s => (∫ x,f x ∂K s).re :=
    funext (fun s => integral_re (hfi s))
  have him : (fun s => ∫ x,(f x).im ∂K s) = fun s => (∫ x,f x ∂K s).im :=
    funext (fun s => integral_im (hfi s))
  rw [hre] at hR
  rw [him] at hI
  have hout : Integrable (fun s => ∫ x,f x ∂K s) μ :=
    Integrable.re_im_iff.mp ⟨hR.1,hI.1⟩
  refine ⟨hout,?_⟩
  apply Complex.ext
  · exact (integral_re hi).symm.trans (hR.2.trans (integral_re hout))
  · exact (integral_im hi).symm.trans (hI.2.trans (integral_im hout))

end PolynomialWigner
