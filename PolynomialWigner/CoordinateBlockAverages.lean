import PolynomialWigner.CoordinateBlockSwap

/-! Genuine conditional block averages and exact centered-product cancellation. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace B]
    (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (ν i)]

def AvoidsCoordinates {A : Type*} (S : Finset ι) (F : (ι → B) → A) : Prop :=
  ∀ x y, (∀ i, i∉S → x i=y i) → F x=F y

def blockAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (F : (ι → B) → E) (x : ι → B) : E :=
  ∫ y, F (mixCoordinates S y x) ∂Measure.pi ν

def blockCentered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (F : (ι → B) → E) : (ι → B) → E := F-blockAverage ν S F

theorem avoidsCoordinates_mix {A : Type*} {S : Finset ι} {F : (ι → B) → A}
    (hF : AvoidsCoordinates S F) (x y : ι → B) : F (mixCoordinates S y x)=F x :=
  hF _ _ (fun i hi => mixCoordinates_outside S y x i hi)

theorem blockAverage_avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (F : (ι → B) → E) : AvoidsCoordinates S (blockAverage ν S F) := by
  intro x y hxy
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1
  funext i
  by_cases hi : i∈S
  · simp [mixCoordinates,hi]
  · simp [mixCoordinates,hi,hxy i hi]

theorem blockAverage_preserves_avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S T : Finset ι) {F : (ι → B) → E} (hF : AvoidsCoordinates T F) :
    AvoidsCoordinates T (blockAverage ν S F) := by
  intro x y hxy
  apply integral_congr_ae
  filter_upwards [] with z
  apply hF
  intro i hi
  by_cases his : i∈S
  · simp [mixCoordinates,his]
  · simp [mixCoordinates,his,hxy i hi]

theorem blockCentered_preserves_avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S T : Finset ι) {F : (ι → B) → E} (hF : AvoidsCoordinates T F) :
    AvoidsCoordinates T (blockCentered ν S F) := by
  intro x y hxy
  exact congrArg₂ (·-·) (hF x y hxy) (blockAverage_preserves_avoids ν S T hF x y hxy)

theorem blockAverage_of_avoids {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ι) {F : (ι → B) → E} (hF : AvoidsCoordinates S F) :
    blockAverage ν S F=F := by
  funext x
  simp only [blockAverage, avoidsCoordinates_mix hF]
  simp

theorem blockAverage_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset ι) (F : (ι → B) → E) :
    blockAverage ν S (blockAverage ν S F)=blockAverage ν S F :=
  blockAverage_of_avoids ν S (blockAverage_avoids ν S F)

theorem integrable_coordinateMix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {F : (ι → B) → E} (hF : Integrable F (Measure.pi ν)) :
    Integrable (fun p : (ι → B) × (ι → B) => F (mixCoordinates S p.2 p.1))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hfmap : Integrable F (((Measure.pi ν).prod (Measure.pi ν)).map Prod.fst) := by
    simpa using hF
  have hf : Integrable (fun p : (ι → B) × (ι → B) => F p.1)
      ((Measure.pi ν).prod (Measure.pi ν)) := hfmap.comp_measurable measurable_fst
  exact ((coordinateBlockSwap_measurePreserving ν S).integrable_comp_emb
    (coordinateBlockSwap S).measurableEmbedding).mpr hf

theorem blockAverage_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {F : (ι → B) → E} (hF : Integrable F (Measure.pi ν)) :
    Integrable (blockAverage ν S F) (Measure.pi ν) :=
  (integrable_coordinateMix ν S hF).integral_prod_left

theorem integral_blockAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {F : (ι → B) → E} (hF : Integrable F (Measure.pi ν)) :
    (∫ x, blockAverage ν S F x ∂Measure.pi ν)=∫ x, F x ∂Measure.pi ν := by
  change (∫ x, ∫ y, F (mixCoordinates S y x) ∂Measure.pi ν ∂Measure.pi ν)=_
  rw [← integral_prod _ (integrable_coordinateMix ν S hF)]
  have hs := coordinateBlockSwap_integral ν S (fun p : (ι → B) × (ι → B) => F p.1)
  change (∫ p, F (mixCoordinates S p.2 p.1) ∂(Measure.pi ν).prod (Measure.pi ν))=
    ∫ p, F p.1 ∂(Measure.pi ν).prod (Measure.pi ν) at hs
  rw [hs]
  simpa using integral_fun_fst (μ := Measure.pi ν) (ν := Measure.pi ν) F

theorem blockAverage_mul_avoids (S : Finset ι) (F H : (ι → B) → ℂ)
    (hH : AvoidsCoordinates S H) :
    blockAverage ν S (fun x => F x*H x)=fun x => blockAverage ν S F x*H x := by
  funext x
  simp only [blockAverage, avoidsCoordinates_mix hH]
  exact integral_mul_const _ _

theorem integral_blockCentered_mul_eq_zero (S : Finset ι) (F H : (ι → B) → ℂ)
    (hH : AvoidsCoordinates S H) (hFH : Integrable (fun x => F x*H x) (Measure.pi ν)) :
    (∫ x, blockCentered ν S F x*H x ∂Measure.pi ν)=0 := by
  have hi : Integrable (fun x => blockAverage ν S F x*H x) (Measure.pi ν) := by
    rw [← blockAverage_mul_avoids ν S F H hH]
    exact blockAverage_integrable ν S hFH
  have he : (∫ x, blockAverage ν S F x*H x ∂Measure.pi ν)=
      ∫ x, F x*H x ∂Measure.pi ν := by
    rw [← blockAverage_mul_avoids ν S F H hH]
    exact integral_blockAverage ν S hFH
  simp only [blockCentered, Pi.sub_apply, sub_mul]
  rw [integral_sub hFH hi,he,sub_self]

end PolynomialWigner
