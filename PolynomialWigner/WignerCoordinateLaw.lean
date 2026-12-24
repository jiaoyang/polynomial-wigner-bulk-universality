import PolynomialWigner.HermitianEntryJets
import PolynomialWigner.CoordinateBlockCommutation

/-! The finite independent coordinate product is exactly the original Wigner law. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def entryMarginal (N : ℕ) (a : EntryIndex k N) : Measure ℂ :=
  μ.map (fun ω => W.entryTuple N ω a)

instance entryMarginal_probability (N : ℕ) (a : EntryIndex k N) :
    IsProbabilityMeasure (W.entryMarginal N a) :=
  isProbabilityMeasure_map (W.measurable_entry N a.1 a.2.1.1 a.2.1.2).aemeasurable

theorem integral_entryProduct (N : ℕ) (F : (EntryIndex k N → ℂ) → ℂ) (hF : Measurable F) :
    (∫ x, F x ∂Measure.pi (W.entryMarginal N))=∫ ω, F (W.entryTuple N ω) ∂μ := by
  change (∫ x, F x ∂Measure.pi (fun a => μ.map (fun ω => W.entryTuple N ω a)))=_
  rw [← W.entryTuple_law N]
  exact integral_map (W.measurable_entryTuple N).aemeasurable hF.aestronglyMeasurable

theorem integrable_entryProduct_iff (N : ℕ) (F : (EntryIndex k N → ℂ) → ℂ)
    (hF : Measurable F) :
    Integrable F (Measure.pi (W.entryMarginal N)) ↔ Integrable (fun ω => F (W.entryTuple N ω)) μ := by
  change Integrable F (Measure.pi (fun a => μ.map (fun ω => W.entryTuple N ω a))) ↔ _
  rw [← W.entryTuple_law N]
  exact integrable_map_measure hF.aestronglyMeasurable (W.measurable_entryTuple N).aemeasurable

end WignerInput
end PolynomialWigner
