import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Swapping any block of independent coordinates preserves the actual product probability law. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner

variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace B]

def mixCoordinates (S : Finset ι) (y x : ι → B) : ι → B :=
  fun i => if i∈S then y i else x i

theorem mixCoordinates_outside (S : Finset ι) (y x : ι → B) (i : ι) (hi : i∉S) :
    mixCoordinates S y x i=x i := by simp [mixCoordinates,hi]

theorem measurable_mixCoordinates (S : Finset ι) :
    Measurable (fun p : (ι → B) × (ι → B) => mixCoordinates S p.1 p.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i∈S
  · simpa [mixCoordinates,hi] using (measurable_pi_apply i).comp measurable_fst
  · simpa [mixCoordinates,hi] using (measurable_pi_apply i).comp measurable_snd

def coordinateBlockSwap (S : Finset ι) : ((ι → B) × (ι → B)) ≃ᵐ ((ι → B) × (ι → B)) where
  toFun p := (mixCoordinates S p.2 p.1, mixCoordinates S p.1 p.2)
  invFun p := (mixCoordinates S p.2 p.1, mixCoordinates S p.1 p.2)
  left_inv p := by
    ext i <;> by_cases hi : i∈S <;> simp [mixCoordinates,hi]
  right_inv p := by
    ext i <;> by_cases hi : i∈S <;> simp [mixCoordinates,hi]
  measurable_toFun := ((measurable_mixCoordinates S).comp measurable_swap).prod_mk
    (measurable_mixCoordinates S)
  measurable_invFun := ((measurable_mixCoordinates S).comp measurable_swap).prod_mk
    (measurable_mixCoordinates S)

@[simp] theorem coordinateBlockSwap_apply (S : Finset ι) (p : (ι → B) × (ι → B)) :
    coordinateBlockSwap S p=(mixCoordinates S p.2 p.1, mixCoordinates S p.1 p.2) := rfl

theorem coordinateBlockSwap_measurePreserving (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset ι) :
    MeasurePreserving (coordinateBlockSwap (B := B) S) ((Measure.pi ν).prod (Measure.pi ν))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow B B ι
  let f : ι → (B×B) → B×B := fun i p => if i∈S then p.swap else p
  have hf (i : ι) : MeasurePreserving (f i) ((ν i).prod (ν i)) ((ν i).prod (ν i)) := by
    by_cases hi : i∈S
    · simpa [f,hi] using (Measure.measurePreserving_swap (μ := ν i) (ν := ν i))
    · simpa [f,hi] using (MeasurePreserving.id ((ν i).prod (ν i)))
  have hp := measurePreserving_pi (fun i => (ν i).prod (ν i))
    (fun i => (ν i).prod (ν i)) hf
  have he := measurePreserving_arrowProdEquivProdArrow B B ι ν ν
  have h := he.comp (hp.comp he.symm)
  convert h using 1
  funext p
  apply Prod.ext <;> funext i <;> by_cases hi : i∈S <;>
    simp [e,f,mixCoordinates,Function.comp_def,MeasurableEquiv.arrowProdEquivProdArrow,hi]

theorem coordinateBlockSwap_integral (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset ι)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ((ι → B) × (ι → B)) → E) :
    (∫ p, F (coordinateBlockSwap S p) ∂(Measure.pi ν).prod (Measure.pi ν)) =
      ∫ p, F p ∂(Measure.pi ν).prod (Measure.pi ν) :=
  (coordinateBlockSwap_measurePreserving ν S).integral_comp' F

end PolynomialWigner
