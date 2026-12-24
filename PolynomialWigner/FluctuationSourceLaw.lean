import PolynomialWigner.FluctuationAveragedMoments
import PolynomialWigner.WignerCoordinateLaw

/-! Measurability and exact law transfer for the averaged row-centered
inverse source. The coordinate-product calculation applies to the original
Wigner probability space without changing the random observable. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
local instance fluctuationSourceMatrixMeasurable {m n R : Type*} [MeasurableSpace R] :
    MeasurableSpace (Matrix m n R) := inferInstanceAs (MeasurableSpace (m → n → R))
local instance fluctuationSourceMatrixBorel {m n : Type*} [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))

namespace FluctuationWord
variable {k d N : ℕ}

theorem measurable_centeredInverseEntry
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφ : Measurable φ)
    (i : Fin (N+1)) : Measurable (centeredInverseEntry ν P z φ i) := by
  have hF : Measurable (rawFactor P z φ (initialFactor i false)) := by
    change Measurable (fun x=>rawFactor P z φ (initialFactor i false) x)
    simpa [rawFactor,initialFactor,markedFunctional,conjugateChoice,eval,Function.comp_def] using
      hφ.comp (measurable_coordinateAtom P z (Atom.inverse ∅ i))
  have hmix := hF.comp ((measurable_mixCoordinates (incidentEntries i)).comp measurable_swap)
  have havg : Measurable (blockAverage ν (incidentEntries i)
      (rawFactor P z φ (initialFactor i false))) :=
    hmix.stronglyMeasurable.integral_prod_right'.measurable
  exact hF.sub havg

theorem measurable_averagedCenteredInverseEntry
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφ : Measurable φ) :
    Measurable (averagedCenteredInverseEntry ν P z φ) :=
  (Finset.measurable_sum _ (fun i _=>measurable_centeredInverseEntry ν P z φ hφ i)).div_const _

end FluctuationWord

namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
open FluctuationWord

theorem integral_entryProduct_real (n : ℕ) (F : (EntryIndex k n → ℂ) → ℝ)
    (hF : Measurable F) :
    (∫x,F x ∂Measure.pi (W.entryMarginal n))=∫ω,F (W.entryTuple n ω) ∂μ := by
  change (∫x,F x ∂Measure.pi (fun a=>μ.map (fun ω=>W.entryTuple n ω a)))=_
  rw [←W.entryTuple_law n]
  exact integral_map (W.measurable_entryTuple n).aemeasurable hF.aestronglyMeasurable

theorem integrable_entryProduct_real_iff (n : ℕ) (F : (EntryIndex k n → ℂ) → ℝ)
    (hF : Measurable F) :
    Integrable F (Measure.pi (W.entryMarginal n)) ↔
      Integrable (fun ω=>F (W.entryTuple n ω)) μ := by
  change Integrable F (Measure.pi (fun a=>μ.map (fun ω=>W.entryTuple n ω a))) ↔ _
  rw [←W.entryTuple_law n]
  exact integrable_map_measure hF.aestronglyMeasurable (W.measurable_entryTuple n).aemeasurable

theorem integral_averagedCenteredInverseEntry_norm_pow
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφ : Measurable φ) (r : ℕ) :
    (∫x,‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ x‖^r
      ∂Measure.pi (W.entryMarginal (N+1)))=
      ∫ω,‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ
        (W.entryTuple (N+1) ω)‖^r ∂μ := by
  change (∫x,‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ x‖^r
      ∂Measure.pi (fun a=>μ.map (fun ω=>W.entryTuple (N+1) ω a)))=_
  rw [←W.entryTuple_law (N+1)]
  exact integral_map (W.measurable_entryTuple (N+1)).aemeasurable
    ((measurable_averagedCenteredInverseEntry _ P z φ hφ).norm.pow_const r).aestronglyMeasurable

theorem integrable_averagedCenteredInverseEntry_norm_pow_iff
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφ : Measurable φ) (r : ℕ) :
    Integrable (fun x=>‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ x‖^r)
      (Measure.pi (W.entryMarginal (N+1))) ↔
      Integrable (fun ω=>‖averagedCenteredInverseEntry (W.entryMarginal (N+1)) P z φ
        (W.entryTuple (N+1) ω)‖^r) μ := by
  change Integrable _ (Measure.pi (fun a=>μ.map (fun ω=>W.entryTuple (N+1) ω a))) ↔ _
  rw [←W.entryTuple_law (N+1)]
  exact integrable_map_measure
    ((measurable_averagedCenteredInverseEntry _ P z φ hφ).norm.pow_const r).aestronglyMeasurable
    (W.measurable_entryTuple (N+1)).aemeasurable

end WignerInput
end PolynomialWigner
