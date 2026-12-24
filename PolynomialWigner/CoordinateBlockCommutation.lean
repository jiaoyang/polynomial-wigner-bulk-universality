import PolynomialWigner.CoordinateBlockMoments

/-! Coordinate block conditional averages commute, including overlapping blocks. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace B]
    (ν : ι → Measure B) [∀ i, IsProbabilityMeasure (ν i)]

theorem coordinateMix_measurePreserving (S : Finset ι) :
    MeasurePreserving (fun p : (ι → B)×(ι → B) => mixCoordinates S p.2 p.1)
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := by
  have hp : MeasurePreserving (Prod.fst : (ι → B)×(ι → B) → (ι → B))
      ((Measure.pi ν).prod (Measure.pi ν)) (Measure.pi ν) := ⟨measurable_fst, by simp⟩
  exact hp.comp (coordinateBlockSwap_measurePreserving ν S)

theorem nestedCoordinateMix_measurePreserving (S T : Finset ι) :
    MeasurePreserving
      (fun p : (ι → B)×((ι → B)×(ι → B)) =>
        mixCoordinates T p.2.2 (mixCoordinates S p.2.1 p.1))
      ((Measure.pi ν).prod ((Measure.pi ν).prod (Measure.pi ν))) (Measure.pi ν) := by
  have ha := measurePreserving_prodAssoc (Measure.pi ν) (Measure.pi ν) (Measure.pi ν)
  exact (coordinateMix_measurePreserving ν T).comp
    (((coordinateMix_measurePreserving ν S).prod (MeasurePreserving.id (Measure.pi ν))).comp ha.symm)

theorem integrable_nestedCoordinateMix (S T : Finset ι) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) :
    Integrable
      (fun p : (ι → B)×((ι → B)×(ι → B)) =>
        F (mixCoordinates T p.2.2 (mixCoordinates S p.2.1 p.1)))
      ((Measure.pi ν).prod ((Measure.pi ν).prod (Measure.pi ν))) :=
  ((nestedCoordinateMix_measurePreserving ν S T).integrable_comp hF.aestronglyMeasurable).mpr hF

theorem blockAverage_comm_of_integrable (S T : Finset ι) (F : (ι → B) → ℂ) (x : ι → B)
    (hF : Integrable (fun p : (ι → B)×(ι → B) =>
      F (mixCoordinates T p.2 (mixCoordinates S p.1 x)))
      ((Measure.pi ν).prod (Measure.pi ν))) :
    blockAverage ν S (blockAverage ν T F) x=blockAverage ν T (blockAverage ν S F) x := by
  let A : ((ι → B)×(ι → B)) → ℂ :=
    fun p => F (mixCoordinates T p.2 (mixCoordinates S p.1 x))
  let C : ((ι → B)×(ι → B)) → ℂ :=
    fun p => F (mixCoordinates S p.1 (mixCoordinates T p.2 x))
  have hac : A ∘ coordinateBlockSwap (S∩T)=C := by
    funext p
    apply congrArg F
    funext i
    by_cases hiS : i∈S <;> by_cases hiT : i∈T <;>
      simp [A,C,Function.comp_def,mixCoordinates,hiS,hiT]
  have hC : Integrable C ((Measure.pi ν).prod (Measure.pi ν)) := by
    rw [← hac]
    exact ((coordinateBlockSwap_measurePreserving ν (S∩T)).integrable_comp_emb
      (coordinateBlockSwap (S∩T)).measurableEmbedding).mpr hF
  have he : (∫ p, C p ∂(Measure.pi ν).prod (Measure.pi ν))=
      ∫ p, A p ∂(Measure.pi ν).prod (Measure.pi ν) := by
    rw [← hac]
    exact coordinateBlockSwap_integral ν (S∩T) A
  change (∫ y, ∫ z, A (y,z) ∂Measure.pi ν ∂Measure.pi ν)=
    ∫ z, ∫ y, C (y,z) ∂Measure.pi ν ∂Measure.pi ν
  rw [← integral_prod A hF, ← integral_prod_symm C hC, he]

theorem blockAverage_comm_ae (S T : Finset ι) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) :
    blockAverage ν S (blockAverage ν T F) =ᵐ[Measure.pi ν]
      blockAverage ν T (blockAverage ν S F) := by
  filter_upwards [(integrable_nestedCoordinateMix ν S T hF).prod_right_ae] with x hx
  exact blockAverage_comm_of_integrable ν S T F x hx

theorem blockCentered_comm_ae (S T : Finset ι) {F : (ι → B) → ℂ}
    (hF : Integrable F (Measure.pi ν)) :
    blockCentered ν S (blockCentered ν T F) =ᵐ[Measure.pi ν]
      blockCentered ν T (blockCentered ν S F) := by
  filter_upwards [blockAverage_sub_ae ν S hF (blockAverage_integrable ν T hF),
    blockAverage_sub_ae ν T hF (blockAverage_integrable ν S hF),
    blockAverage_comm_ae ν S T hF] with x hxS hxT hx
  simp only [blockCentered, Pi.sub_apply] at *
  rw [hxS,hxT,hx]
  ring

end PolynomialWigner
