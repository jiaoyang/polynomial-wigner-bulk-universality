import PolynomialWigner.FluctuationFactorGrowth
import PolynomialWigner.FluctuationSourceLaw
import PolynomialWigner.FluctuationProductMoments

/-! All moments of the actual independent-coordinate resolvent factors,
proved directly from their polynomial envelope and Wigner entry moments. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
local instance factorProductIntegrabilityMeasurableMatrix {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance factorProductIntegrabilityBorelMatrix {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem entryProduct_allNormMoments_of_growth (N : ℕ) (hN : 0 < N)
    (F : (EntryIndex k N→ℂ)→ℂ) (hF : Measurable F) (A : ℝ) (hA : 0≤A) (m : ℕ)
    (hb : ∀x,‖F x‖≤A*scaledEntryEnvelope N x^m) :
    AllNormMoments (Measure.pi (W.entryMarginal N)) F := by
  have hpow (q : ℕ) : Integrable (fun x=>‖F x‖^q) (Measure.pi (W.entryMarginal N)) :=
    (W.integrable_entryProduct_real_iff N _ (hF.norm.pow_const q)).mpr
      (W.tuple_norm_moment_of_scaledEnvelope_bound N hN F hF A hA m hb q).1
  refine ⟨(integrable_norm_iff hF.aestronglyMeasurable).mp ?_,fun q _=>hpow q⟩
  simpa only [pow_one] using hpow 1

end WignerInput
namespace FluctuationWord
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

 theorem rawFactor_allNormMoments_of_growth (W : WignerInput k β Ω μ)
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφm : Measurable φ)
    (K A : ℝ) (hK : 0≤K) (hA : 0≤A) (hφ : ∀X,‖φ X‖≤K*‖X‖) (m : ℕ)
    (hAtom : ∀x b,‖coordinateAtom P z b x‖≤A*scaledEntryEnvelope (N+1) x^m)
    (f : Factor (Fin (N+1))) :
    AllNormMoments (Measure.pi (W.entryMarginal (N+1))) (rawFactor P z φ f) := by
  apply W.entryProduct_allNormMoments_of_growth (N+1) (Nat.succ_pos N) _
    (measurable_rawFactor P z φ hφm f) (K*((d+1:ℝ)*(1+A))^f.word.length) (by positivity)
    (m*f.word.length)
  intro x
  rw [rawFactor,norm_markedFunctional]
  apply (hφ _).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (coordinateWord_growth P z (Nat.succ_pos N) A hA m f.word.length hAtom f.word le_rfl x) hK

 theorem adjustedFactor_allNormMoments_of_growth (W : WignerInput k β Ω μ)
    (P : Pencil k d) (D : DysonData P) (z : ℂ) (φ : InternalMatrix d →+ ℂ) (hφm : Measurable φ)
    (K A Q : ℝ) (hK : 0≤K) (hA : 0≤A) (hQ : 0≤Q)
    (hφ : ∀X,‖φ X‖≤K*‖X‖) (hQz : ‖(D.M z)⁻¹‖≤Q) (m : ℕ)
    (hAtom : ∀x b,‖coordinateAtom P z b x‖≤A*scaledEntryEnvelope (N+1) x^m)
    (f : Factor (Fin (N+1))) :
    AllNormMoments (Measure.pi (W.entryMarginal (N+1))) (adjustedRawFactor P D z φ f) :=
  W.entryProduct_allNormMoments_of_growth (N+1) (Nat.succ_pos N) _
    (measurable_adjustedRawFactor P D z φ hφm f)
    (K*(((d+1:ℝ)*(1+A))^f.word.length+Q)) (by positivity) (m*f.word.length)
    (adjustedRawFactor_growth P D z A K Q hA hK hQ m f.word.length hAtom φ hφ hQz f le_rfl)

end FluctuationWord
end PolynomialWigner
