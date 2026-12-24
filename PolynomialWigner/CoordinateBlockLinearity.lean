import PolynomialWigner.CoordinateBlockAverages
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Linearity and conjugation of the genuine independent-coordinate block averages. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace B]
    (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (ν i)]

theorem blockAverage_add_ae (S : Finset ι) {F G : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) (hG : Integrable G (Measure.pi ν)) :
    blockAverage ν S (F+G) =ᵐ[Measure.pi ν] blockAverage ν S F+blockAverage ν S G := by
  filter_upwards [(integrable_coordinateMix ν S hF).prod_right_ae,
    (integrable_coordinateMix ν S hG).prod_right_ae] with x hxF hxG
  exact integral_add hxF hxG

theorem blockAverage_sub_ae (S : Finset ι) {F G : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) (hG : Integrable G (Measure.pi ν)) :
    blockAverage ν S (F-G) =ᵐ[Measure.pi ν] blockAverage ν S F-blockAverage ν S G := by
  filter_upwards [(integrable_coordinateMix ν S hF).prod_right_ae,
    (integrable_coordinateMix ν S hG).prod_right_ae] with x hxF hxG
  exact integral_sub hxF hxG

theorem blockCentered_add_ae (S : Finset ι) {F G : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) (hG : Integrable G (Measure.pi ν)) :
    blockCentered ν S (F+G) =ᵐ[Measure.pi ν] blockCentered ν S F+blockCentered ν S G := by
  filter_upwards [blockAverage_add_ae ν S hF hG] with x hx
  simp only [blockCentered, Pi.sub_apply, Pi.add_apply] at *
  rw [hx]
  ring

theorem blockAverage_finset_sum_ae {κ : Type*} (S : Finset ι) (s : Finset κ)
    {F : κ → (ι → B) → ℂ} (hF : ∀ a∈s, Integrable (F a) (Measure.pi ν)) :
    blockAverage ν S (fun x => ∑ a∈s, F a x) =ᵐ[Measure.pi ν]
      fun x => ∑ a∈s, blockAverage ν S (F a) x := by
  have hi : ∀ᵐ x ∂Measure.pi ν, ∀ a∈s,
      Integrable (fun y => F a (mixCoordinates S y x)) (Measure.pi ν) := by
    rw [s.eventually_all]
    intro a ha
    exact (integrable_coordinateMix ν S (hF a ha)).prod_right_ae
  filter_upwards [hi] with x hx
  exact integral_finset_sum s hx

theorem blockCentered_finset_sum_ae {κ : Type*} (S : Finset ι) (s : Finset κ)
    {F : κ → (ι → B) → ℂ} (hF : ∀ a∈s, Integrable (F a) (Measure.pi ν)) :
    blockCentered ν S (fun x => ∑ a∈s, F a x) =ᵐ[Measure.pi ν]
      fun x => ∑ a∈s, blockCentered ν S (F a) x := by
  filter_upwards [blockAverage_finset_sum_ae ν S s hF] with x hx
  simp only [blockCentered, Pi.sub_apply]
  rw [hx, Finset.sum_sub_distrib]

theorem blockAverage_const_mul (S : Finset ι) (c : ℂ) (F : (ι → B) → ℂ) :
    blockAverage ν S (fun x => c*F x)=fun x => c*blockAverage ν S F x := by
  funext x
  exact integral_const_mul _ _

theorem blockCentered_const_mul (S : Finset ι) (c : ℂ) (F : (ι → B) → ℂ) :
    blockCentered ν S (fun x => c*F x)=fun x => c*blockCentered ν S F x := by
  funext x
  simp only [blockCentered, Pi.sub_apply, blockAverage_const_mul, mul_sub]

theorem blockAverage_conj (S : Finset ι) (F : (ι → B) → ℂ) :
    blockAverage ν S (fun x => star (F x))=fun x => star (blockAverage ν S F x) := by
  funext x
  exact integral_conj

theorem blockCentered_conj (S : Finset ι) (F : (ι → B) → ℂ) :
    blockCentered ν S (fun x => star (F x))=fun x => star (blockCentered ν S F x) := by
  funext x
  simp only [blockCentered, Pi.sub_apply, blockAverage_conj, star_sub]

end PolynomialWigner
