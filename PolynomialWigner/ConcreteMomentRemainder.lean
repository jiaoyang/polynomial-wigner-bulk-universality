import PolynomialWigner.ActualLocalizedMomentIdentity
import PolynomialWigner.CompactMajorantMoments
import PolynomialWigner.ActualZeroEntryEvent
import PolynomialWigner.ActualMomentMajorant

/-! A concrete Taylor majorant in the actual high-moment identity. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual moment identity with canonical compact majorants. All
conditional derivative and integrability premises have been discharged. -/
theorem concrete_localized_high_moment_identity [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (N : ℕ) (hN : 0 < N) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (hL : 1 ≤ L)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (hrough : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (G : (EntryIndex k N × Bool) → Set Ω) (C₀ δ : (EntryIndex k N × Bool) → ℝ)
    (hC₀ : ∀ v, 0 ≤ C₀ v) (hδ : ∀ v, 0 ≤ δ v)
    (hG : ∀ v, MeasurableSet (G v))
    (hgood : ∀ v ω, ω ∈ G v →
      entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L
        (W.entryTuple N ω) ≤ C₀ v)
    (hbad : ∀ v, μ (G v)ᶜ ≤ ENNReal.ofReal (δ v)) :
    let X := fun ω r => W.X N r ω
    let Gs := fun ω => P.physicalResolvent T.zs (X ω)
    let Gt := fun ω => P.physicalResolvent T.zt (X ω)
    let Y := fun ω => P.physicalTwoResolvent T.zs T.zt (X ω) T.Ba
    let F := fun ω => actualHighMomentTest P T l m (X ω)
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection P.K v.1 v.2
    ∃ H : (EntryIndex k N × Bool) → ℝ, (∀ v, 0 ≤ H v) ∧ ∃ R : ℂ,
      (∫ ω, φ (P.physicalRandomPart (X ω) * Y ω -
        ∑ v, W.entryCoordinateVariance N v • (U v * (Gs ω * U v * Y ω + Y ω * U v * Gt ω))) * F ω ∂μ) =
        (∑ v, W.entryCoordinateVariance N v *
          ∫ ω, φ (U v * Y ω) * actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω) ∂μ) +
        (∑ v, ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ∑ v, (C₀ v * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L +
        (Real.sqrt (H v) * Real.sqrt (δ v)) * W.entryExceptionalConstant L) := by
  dsimp only
  let C := fun v : EntryIndex k N × Bool =>
    entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L
  have hd := fun v q => continuous_actualEntryMomentDerivative P p hP T l m φ v q
  have hp := fun v q => polynomialBound_actualEntryMomentDerivative P p hP T l
    entryNormEnvelope entryNormEnvelope_one_le hrough m φ v q
  choose H hH hHi using fun v : EntryIndex k N × Bool =>
    W.entryJetMajorant_weighted_second_moments N hN v.1
      (actualEntryMomentDerivative P p hP T l m φ v) (hd v) L (2*L+2)
      (fun q _ => hp v q)
  refine ⟨H,hH,?_⟩
  apply W.actual_localized_high_moment_identity P p hP N hN T l m L hL φ hrough
    C G C₀ H δ
    (fun v => entryJetMajorant_nonneg _ (hd v) _ _)
    hC₀ hδ
    (fun v => (continuous_entryJetMajorant _ (hd v) _ _).measurable) hG
  · intro v y x q hq s t hs ht
    rw [actualEntryMomentDerivative_frozen P p hP T l m φ v q y (⟨s,t⟩ : ℂ)]
    exact norm_derivative_le_entryJetMajorant _ (hd v) v.1 L q hq x y s t hs ht
  · exact fun v q hq => (hHi v q hq).1
  · exact fun v q hq => (hHi v q hq).2
  · exact hgood
  · exact hbad

/-- The canonical moment remainder majorant is derived from a zero-entry
one-resolvent event and a small-entry cutoff, with exponent `2m+2` independent
of cumulant truncation order. -/
theorem concrete_high_moment_identity_of_zero [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (N : ℕ) (hN : 0 < N) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (hL : 1 ≤ L)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (hrough : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (G : (EntryIndex k N × Bool) → Set Ω) (δ : (EntryIndex k N × Bool) → ℝ)
    (M K CB P₀ ρ : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP₀ : 0 ≤ P₀) (hρ : 0 ≤ ρ)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hδ : ∀ v, 0 ≤ δ v) (hG : ∀ v, MeasurableSet (G v))
    (hzero : ∀ v ω, ω ∈ G v → ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs)
        (hermitianMatricesFromEntries (replaceEntry v.1 0
          (fun j : OtherEntry v.1 => W.entryTuple N ω j))))⁻¹) i j‖ ≤ M)
    (hentry : ∀ v ω, ω ∈ G v → ‖W.entryTuple N ω v.1‖ ≤ ρ)
    (hsmall : (((2*(d+1) : ℕ) : ℝ)^2)*M*(4*K*ρ) ≤ 1/2)
    (hcorrection : 2*(((2*(d+1) : ℕ) : ℝ)^3)*M*(4*K*ρ) ≤ 1)
    (hbad : ∀ v, μ (G v)ᶜ ≤ ENNReal.ofReal (δ v)) :
    let X := fun ω r => W.X N r ω
    let Gs := fun ω => P.physicalResolvent T.zs (X ω)
    let Gt := fun ω => P.physicalResolvent T.zt (X ω)
    let Y := fun ω => P.physicalTwoResolvent T.zs T.zt (X ω) T.Ba
    let F := fun ω => actualHighMomentTest P T l m (X ω)
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection P.K v.1 v.2
    ∃ H : (EntryIndex k N × Bool) → ℝ, (∀ v, 0 ≤ H v) ∧ ∃ R : ℂ,
      (∫ ω, φ (P.physicalRandomPart (X ω) * Y ω -
        ∑ v, W.entryCoordinateVariance N v • (U v * (Gs ω * U v * Y ω + Y ω * U v * Gt ω))) * F ω ∂μ) =
        (∑ v, W.entryCoordinateVariance N v *
          ∫ ω, φ (U v * Y ω) * actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω) ∂μ) +
        (∑ v, ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ∑ v, ((actualMomentMajorantConstant (d := d) (2*M) K CB P₀ l.length m L * (N : ℝ)^(2*m+2)) * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L +
        (Real.sqrt (H v) * Real.sqrt (δ v)) * W.entryExceptionalConstant L) := by
  apply W.concrete_localized_high_moment_identity P p hP N hN T l m L hL φ hrough
    G (fun _ => actualMomentMajorantConstant (d := d) (2*M) K CB P₀ l.length m L *
      (N : ℝ)^(2*m+2)) δ
    (fun _ => mul_nonneg (actualMomentMajorantConstant_nonneg _ _ _ _ _ _ _
      (by positivity) hK hP₀) (pow_nonneg (Nat.cast_nonneg _) _)) hδ hG
  · intro v ω hω
    exact actualEntryMomentMajorant_bound_of_zero P p hP T l m L φ v (W.entryTuple N ω)
      M K CB P₀ ρ hM hK hP₀ hρ hN hKentries hB hD (hφ v)
      (hzero v ω hω) (hentry v ω hω) hsmall hcorrection
  · exact hbad

end WignerInput
end PolynomialWigner
