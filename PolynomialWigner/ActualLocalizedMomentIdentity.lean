import PolynomialWigner.IntegratedCumulantIdentity
import PolynomialWigner.AveragedLocalizedRemainder
import PolynomialWigner.JetPolynomialGrowth
import PolynomialWigner.PolynomialGrowth

/-!
# Localized cumulant identity for the actual high-moment observables

The entire independent-entry expansion is instantiated with the actual
resolvent jets and high-moment test. Smoothness, frozen consistency,
measurability, integrability, entry covariance normalization, and cancellation
of differentiated resolvents have all been derived. Only the deterministic
rough inverse bounds and the quantitative good-event estimates remain as
analytic inputs.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual scalar high-moment cumulant identity with localized remainder.
No abstract derivative family or cumulant identity is assumed. -/
theorem actual_localized_high_moment_identity [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (N : ℕ) (hN : 0 < N) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (hL : 1 ≤ L)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (hrough : ∀ S ∈ T :: l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹))
    (C : (EntryIndex k N × Bool) → (EntryIndex k N → ℂ) → ℝ)
    (G : (EntryIndex k N × Bool) → Set Ω) (C₀ H δ : (EntryIndex k N × Bool) → ℝ)
    (hC : ∀ v z, 0 ≤ C v z) (hC₀ : ∀ v, 0 ≤ C₀ v) (hδ : ∀ v, 0 ≤ δ v)
    (hCm : ∀ v, Measurable (C v)) (hG : ∀ v, MeasurableSet (G v))
    (hderiv : ∀ v y (x : ℂ) q, q ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| →
      ‖(actualEntryMomentJet P p hP T l m φ v y).value q s t‖ ≤ C v (replaceEntry v.1 x y))
    (hi₂ : ∀ v q, q ≤ 2*L+2 → Integrable
      (fun ω => (C v (W.entryTuple N ω) * ‖W.entryTuple N ω v.1‖ ^ q)^2) μ)
    (hm₂ : ∀ v q, q ≤ 2*L+2 →
      (∫ ω, (C v (W.entryTuple N ω) * ‖W.entryTuple N ω v.1‖ ^ q)^2 ∂μ) ≤ H v)
    (hgood : ∀ v ω, ω ∈ G v → C v (W.entryTuple N ω) ≤ C₀ v)
    (hbad : ∀ v, μ (G v)ᶜ ≤ ENNReal.ofReal (δ v)) :
    let X := fun ω r => W.X N r ω
    let Gs := fun ω => P.physicalResolvent T.zs (X ω)
    let Gt := fun ω => P.physicalResolvent T.zt (X ω)
    let Y := fun ω => P.physicalTwoResolvent T.zs T.zt (X ω) T.Ba
    let F := fun ω => actualHighMomentTest P T l m (X ω)
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection P.K v.1 v.2
    ∃ R : ℂ,
      (∫ ω, φ (P.physicalRandomPart (X ω) * Y ω -
        ∑ v, W.entryCoordinateVariance N v • (U v * (Gs ω * U v * Y ω + Y ω * U v * Gt ω))) * F ω ∂μ) =
        (∑ v, W.entryCoordinateVariance N v *
          ∫ ω, φ (U v * Y ω) * actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω) ∂μ) +
        (∑ v, ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ∑ v, (C₀ v * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L +
        (Real.sqrt (H v) * Real.sqrt (δ v)) * W.entryExceptionalConstant L) := by
  classical
  dsimp only
  have hDi (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
      Integrable (fun ω => actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω)) μ :=
    integrable_actualEntryMomentDerivative μ P p hP T l (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hrough m φ v q
  have hFi (v : EntryIndex k N × Bool) :
      Integrable (fun ω => (entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
        actualEntryMomentDerivative P p hP T l m φ v (0,0) (W.entryTuple N ω)) μ :=
    integrable_coordinate_actualEntryMomentDerivative μ P p hP T l
      (W.entryTuple N) (W.measurable_entryTuple N) entryNormEnvelope entryNormEnvelope_one_le
      norm_le_entryNormEnvelope (W.integrable_entryEnvelope_pow N) hrough m φ v (0,0)
  choose rr hr hb using fun v : EntryIndex k N × Bool =>
    W.averaged_entry_cumulant_localized N hN v.1 v.2 L
      (actualEntryMomentDerivative P p hP T l m φ v) (actualEntryMomentJet P p hP T l m φ v)
      (C v) (G v) (C₀ v) (H v) (δ v) (hC v) (hC₀ v) (hδ v) (hCm v) (hG v)
      (fun q _ => measurable_actualEntryMomentDerivative P p hP T l m φ v q)
      (fun q _ => hDi v q) (hFi v)
      (fun y q x => actualEntryMomentDerivative_frozen P p hP T l m φ v q y x)
      (hderiv v) (hi₂ v) (hm₂ v) (hgood v) (hbad v)
  have hrep (v : EntryIndex k N × Bool) (ω : Ω) :
      replaceEntry v.1 (W.entryTuple N ω v.1) (fun j : OtherEntry v.1 => W.entryTuple N ω j) =
        W.entryTuple N ω := replaceEntry_original (fun j ω => W.entryTuple N ω j) v.1 ω
  have hprod (v : EntryIndex k N × Bool) (qA qF : ℕ × ℕ) :=
    integrable_actualCoefficientTestProduct μ P p hP T l (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hrough m v.1
      (physicalBlocks.symm (physicalLift T.Ba))
      (physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2)) qA qF
  refine ⟨∑ v, rr v,?_,?_⟩
  · calc
      _ = ∫ ω, ∑ v : EntryIndex k N × Bool,
          ((entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
            (φ (physicalEntryDirection P.K v.1 v.2 *
              P.physicalTwoResolvent T.zs T.zt (fun r => W.X N r ω) T.Ba) *
                actualHighMomentTest P T l m (fun r => W.X N r ω)) -
          W.entryCoordinateVariance N v *
            (φ (physicalEntryDirection P.K v.1 v.2 *
              (P.physicalResolvent T.zs (fun r => W.X N r ω) * physicalEntryDirection P.K v.1 v.2 *
                  P.physicalTwoResolvent T.zs T.zt (fun r => W.X N r ω) T.Ba +
                P.physicalTwoResolvent T.zs T.zt (fun r => W.X N r ω) T.Ba *
                  physicalEntryDirection P.K v.1 v.2 * P.physicalResolvent T.zt (fun r => W.X N r ω))) *
              actualHighMomentTest P T l m (fun r => W.X N r ω))) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact W.projected_entry_defect_sum P N ω φ _ _ _ _
      _ = _ := by
        apply finite_cumulant_second_order_cancellation
        · intro v
          simpa only [W.actualEntryMomentDerivative_zero] using hFi v
        · intro v
          simpa only [P.hermitianProjectedJet_first,actualHighMomentJet_value,hrep,
            W.hermitianMatricesFromEntries_entryTuple] using hprod v (if v.2 then (0,1) else (1,0)) (0,0)
        · intro v
          simpa only [P.hermitianProjectedJet_value,hrep,W.hermitianMatricesFromEntries_entryTuple,
            actualHighMomentDerivative,entryJetObservable] using hprod v (0,0) (if v.2 then (0,1) else (1,0))
        · intro v
          have hh := hr v
          rw [W.entryCumulant_extract_matching N hN v.1 v.2 L hL] at hh
          simpa only [W.actualEntryMomentDerivative_zero,W.actualEntryMomentDerivative_first] using hh
  · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v _ => hb v))

end WignerInput
end PolynomialWigner
