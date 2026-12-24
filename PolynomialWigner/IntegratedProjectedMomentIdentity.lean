import PolynomialWigner.ActualProjectedMomentSource
import PolynomialWigner.IntegratedWordChannels

/-! The exact integrated energy, Dyson source, cumulant channels and Taylor residual. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- Every actual term in the random-pencil defect is integrable before
using a local law or taking the cumulant expansion. -/
theorem integrable_actualEntryDefectTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ)
    (hrough : ∀ S ∈ T::l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹)) :
    Integrable (fun ω => W.actualEntryDefectTuple P p hP T l m φ (W.entryTuple N ω)) μ := by
  unfold actualEntryDefectTuple
  apply Integrable.add
  · apply integrable_finset_sum
    intro v _
    apply Integrable.sub
    · exact integrable_coordinate_actualEntryMomentDerivative μ P p hP T l
        (W.entryTuple N) (W.measurable_entryTuple N) entryNormEnvelope entryNormEnvelope_one_le
        (fun z a => norm_le_entryNormEnvelope z a) (W.integrable_entryEnvelope_pow N)
        hrough m (normalizedPhysicalTraceFunctional N φ) v (0,0)
    · exact (integrable_actualEntryMomentDerivative μ P p hP T l (W.entryTuple N)
        (W.measurable_entryTuple N) entryNormEnvelope entryNormEnvelope_one_le
        (W.integrable_entryEnvelope_pow N) hrough m (normalizedPhysicalTraceFunctional N φ) v
        (if v.2 then (0,1) else (1,0))).const_mul _
  · unfold actualSecondCumulantTuple
    apply integrable_finset_sum
    intro v _
    have hh := integrable_actualCoefficientTestProduct μ P p hP T l (W.entryTuple N)
      (W.measurable_entryTuple N) entryNormEnvelope entryNormEnvelope_one_le
      (W.integrable_entryEnvelope_pow N) hrough m v.1
      (physicalBlocks.symm (physicalLift T.Ba))
      (physicalWordFunctional (normalizedPhysicalTraceFunctional N φ) (physicalEntryDirection P.K v.1 v.2))
      (0,0) (if v.2 then (0,1) else (1,0))
    simpa only [mul_assoc] using hh.const_mul (W.entryCoordinateVariance N v)

/-- Integrability of the source follows from its proved entry-jet expression
and actual trace-energy moments. -/
theorem integrable_actualProjectedSourceTuple {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : InternalMatrix d →L[ℂ] ℂ)
    (hrough : ∀ j, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T j).zt else (T j).zs) (hermitianMatricesFromEntries z))⁻¹)) :
    Integrable (fun ω => W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m φ
      (W.entryTuple N ω)) μ := by
  unfold actualProjectedSourceTuple
  simp only [W.hermitianMatricesFromEntries_entryTuple]
  apply (W.integrable_actualHighMomentEnergy P p hP T m hrough i).sub
  apply W.integrable_actualEntryDefectTuple P p hP (T i) (List.ofFn T) m φ
  intro S hS b
  rcases List.mem_cons.mp hS with hS | hS
  · subst S; exact hrough i b
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS
    exact hrough j b

/-- The scalar projected identity after integration, retaining the actual
Taylor residual whose arbitrary-power bound was separately proved. -/
theorem integral_actualProjectedMoment_identity {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m L : ℕ) (i : Fin n) (φ : InternalMatrix d →L[ℂ] ℂ)
    (hrough : ∀ j, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T j).zt else (T j).zs) (hermitianMatricesFromEntries z))⁻¹)) :
    (∫ ω, (T i).matrixValue P (fun r => W.X N r ω)*
      actualHighMomentTest P (T i) (List.ofFn T) m (fun r => W.X N r ω) ∂μ) =
      (∫ ω, W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m φ (W.entryTuple N ω) ∂μ)+
      (∫ ω, W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ (W.entryTuple N ω) ∂μ)+
      (∫ ω, W.actualHigherCumulantTuple P p hP (T i) (List.ofFn T) m L
        (normalizedPhysicalTraceFunctional N φ) (W.entryTuple N ω) ∂μ)+
      W.actualMomentCumulantResidual (N := N) P p hP (T i) (List.ofFn T) m L
        (normalizedPhysicalTraceFunctional N φ) := by
  have hrough' : ∀ S ∈ T i::List.ofFn T, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) := by
    intro S hS b
    rcases List.mem_cons.mp hS with hS | hS
    · subst S; exact hrough i b
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS
      exact hrough j b
  have hsource : (∫ ω, W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m φ
      (W.entryTuple N ω) ∂μ) =
      (∫ ω, (T i).matrixValue P (fun r => W.X N r ω)*
        actualHighMomentTest P (T i) (List.ofFn T) m (fun r => W.X N r ω) ∂μ)-
      (∫ ω, W.actualEntryDefectTuple P p hP (T i) (List.ofFn T) m φ (W.entryTuple N ω) ∂μ) := by
    unfold actualProjectedSourceTuple
    simp only [W.hermitianMatricesFromEntries_entryTuple]
    exact integral_sub (W.integrable_actualHighMomentEnergy P p hP T m hrough i)
      (W.integrable_actualEntryDefectTuple P p hP (T i) (List.ofFn T) m φ hrough')
  rw [hsource,W.integral_actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m φ hrough',
    W.integral_actualHigherCumulantTuple P p hP (T i) (List.ofFn T) m L
      (normalizedPhysicalTraceFunctional N φ) hrough']
  unfold actualMomentCumulantResidual
  dsimp only
  have he (ω : Ω) := W.actualEntryDefectTuple_original (N := N) P p hP (T i) (List.ofFn T) m φ ω
  simp_rw [he]
  have hc (v : EntryIndex k N × Bool) (ω : Ω) :=
    actualCoefficientDerivative_zero_eq P p hP (T i) φ v (W.entryTuple N ω)
  simp_rw [hc,W.hermitianMatricesFromEntries_entryTuple]
  ring

/-- Summing the actual projected cumulant identities gives the exact energy
balance used for the final Hölder--Young absorption. -/
theorem integral_actualProjectedMoment_energy {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m L : ℕ) (φ : Fin n → InternalMatrix d →L[ℂ] ℂ)
    (hrough : ∀ j, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T j).zt else (T j).zs) (hermitianMatricesFromEntries z))⁻¹)) :
    (((∫ ω, regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^(2*m+2) ∂μ)-
      (∫ ω, regularTraceSize (fun j => (T j).matrixValue P (fun r => W.X N r ω))^(2*m) ∂μ) : ℝ) : ℂ) =
      (∑ i, ∫ ω, W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m (φ i) (W.entryTuple N ω) ∂μ)+
      (∑ i, ∫ ω, W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m (φ i) (W.entryTuple N ω) ∂μ)+
      (∑ i, ∫ ω, W.actualHigherCumulantTuple P p hP (T i) (List.ofFn T) m L
        (normalizedPhysicalTraceFunctional N (φ i)) (W.entryTuple N ω) ∂μ)+
      ∑ i, W.actualMomentCumulantResidual (N := N) P p hP (T i) (List.ofFn T) m L
        (normalizedPhysicalTraceFunctional N (φ i)) := by
  rw [←W.integral_actualHighMomentTest_energy P p hP T m hrough]
  calc
    _ = ∑ i, ((∫ ω, W.actualProjectedSourceTuple P p hP (T i) (List.ofFn T) m (φ i) (W.entryTuple N ω) ∂μ)+
        (∫ ω, W.actualSecondCumulantTuple P p hP (T i) (List.ofFn T) m (φ i) (W.entryTuple N ω) ∂μ)+
        (∫ ω, W.actualHigherCumulantTuple P p hP (T i) (List.ofFn T) m L
          (normalizedPhysicalTraceFunctional N (φ i)) (W.entryTuple N ω) ∂μ)+
        W.actualMomentCumulantResidual (N := N) P p hP (T i) (List.ofFn T) m L
          (normalizedPhysicalTraceFunctional N (φ i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact W.integral_actualProjectedMoment_identity P p hP T m L i (φ i) hrough
    _ = _ := by simp only [Finset.sum_add_distrib]

end WignerInput
end PolynomialWigner
