import PolynomialWigner.ActualFluctuationWordBounds
import PolynomialWigner.FluctuationCenteredWords
import PolynomialWigner.FluctuationWordStructure
import PolynomialWigner.CoordinateBlockMoments

/-! Removing the physical deterministic inverse from primitive factors
exposes the square-root gain that survives conditional centering. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace FluctuationWord
variable {k d N : ℕ}

 theorem norm_markedFunctional {R : Type*} [AddGroup R] (b : Bool) (φ : R →+ ℂ) (x : R) :
    ‖markedFunctional b φ x‖=‖φ x‖ := by cases b <;> simp [markedFunctional,conjugateChoice]

def factorReference (D : DysonData (P : Pencil k d)) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (f : Factor (Fin (N+1))) : ℂ :=
  if degree f.word=0 then markedFunctional f.mark φ ((D.M z)⁻¹) else 0

def adjustedRawFactor (P : Pencil k d) (D : DysonData P) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (f : Factor (Fin (N+1)))
    (x : EntryIndex k (N+1) → ℂ) : ℂ :=
  rawFactor P z φ f x-factorReference D z φ f

 theorem centeredFactor_eq_adjusted_ae
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (D : DysonData P) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (f : Factor (Fin (N+1)))
    (hint : Integrable (rawFactor P z φ f) (Measure.pi ν)) :
    centeredFactor ν P z φ f =ᵐ[Measure.pi ν]
      blockCentered ν (incidentEntries f.root) (adjustedRawFactor P D z φ f) := by
  have hh := blockAverage_sub_ae ν (incidentEntries f.root) hint
    (integrable_const (factorReference D z φ f))
  filter_upwards [hh] with x hx
  simp only [centeredFactor,blockCentered,adjustedRawFactor,Pi.sub_apply] at *
  change rawFactor P z φ f x-blockAverage ν (incidentEntries f.root) (rawFactor P z φ f) x=
    rawFactor P z φ f x-factorReference D z φ f-
      blockAverage ν (incidentEntries f.root)
        (rawFactor P z φ f-fun _=>factorReference D z φ f) x
  rw [hx]
  simp only [blockAverage,integral_const,measureReal_univ_eq_one,one_smul]
  ring

 theorem integral_centeredFactor_pow_le_adjusted
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (D : DysonData P) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (f : Factor (Fin (N+1))) (r : ℕ) (hr : 0 < r)
    (hint : Integrable (rawFactor P z φ f) (Measure.pi ν))
    (hpow : Integrable (fun x=>‖adjustedRawFactor P D z φ f x‖^r) (Measure.pi ν)) :
    (∫x,‖centeredFactor ν P z φ f x‖^r ∂Measure.pi ν) ≤
      2^r*(∫x,‖adjustedRawFactor P D z φ f x‖^r ∂Measure.pi ν) := by
  have hadj : Integrable (adjustedRawFactor P D z φ f) (Measure.pi ν) :=
    hint.sub (integrable_const _)
  have he := centeredFactor_eq_adjusted_ae ν P D z φ f hint
  have he' : (fun x=>‖centeredFactor ν P z φ f x‖^r) =ᵐ[Measure.pi ν]
      fun x=>‖blockCentered ν (incidentEntries f.root) (adjustedRawFactor P D z φ f) x‖^r :=
    he.mono (fun x hx=>congrArg (fun u : ℂ=>‖u‖^r) hx)
  rw [integral_congr_ae he']
  exact integral_norm_blockCentered_pow_le ν _ r hr hadj hpow

end FluctuationWord
end PolynomialWigner
