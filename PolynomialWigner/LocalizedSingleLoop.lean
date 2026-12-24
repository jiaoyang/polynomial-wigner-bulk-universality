import PolynomialWigner.SingleProductCalculus
import PolynomialWigner.MicroscopicHigherCumulants
import PolynomialWigner.AveragedLocalizedRemainder
import PolynomialWigner.CompactMajorantMoments
import PolynomialWigner.CumulantDysonAssembly

/-! The scalar loop equation for actual finite products, with genuine jets
and a localized quantitative Taylor remainder. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- All analytic differentiation and integrability hypotheses are proved
from the actual pencil. The Taylor majorant is the canonical compact-box
supremum, whose weighted second moments exist by the Wigner moment bounds. -/
theorem concrete_localized_scalar_loop_identity [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (N : ℕ) (hN : 0<N) (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (L : ℕ) (hL : 1≤L)
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀ S∈l,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))
    (G : (EntryIndex k N × Bool) → Set Ω) (C₀ δ : (EntryIndex k N × Bool) → ℝ)
    (hC₀ : ∀ v,0≤C₀ v) (hδ : ∀ v,0≤δ v) (hG : ∀ v,MeasurableSet (G v))
    (hgood : ∀ v ω,ω∈G v →
      entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ l v) v.1 L (W.entryTuple N ω)≤C₀ v)
    (hbad : ∀ v,μ (G v)ᶜ≤ENNReal.ofReal (δ v)) :
    let X := fun ω r=>W.X N r ω
    let Rz := fun ω=>P.physicalResolvent ζ (X ω)
    let F := fun ω=>singleTraceProductValue P l (X ω)
    let U := fun v : EntryIndex k N × Bool=>physicalEntryDirection P.K v.1 v.2
    let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
    ∃ H : (EntryIndex k N × Bool) → ℝ,(∀ v,0≤H v) ∧∃ R : ℂ,
      (∫ ω,(quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (Rz ω))+τ (W.actualCovarianceError P N (Rz ω)*Rz ω))*F ω ∂μ)=
        -((∑ v,W.entryCoordinateVariance N v*∫ ω,τ (U v*Rz ω)*
          singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ)+
          (∑ v,∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
            ∫ ω,singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ)+R) ∧
      ‖R‖≤∑ v,(C₀ v*(Real.sqrt N)⁻¹^(L+2)*W.entryRemainderConstant L+
        (Real.sqrt (H v)*Real.sqrt (δ v))*W.entryExceptionalConstant L) := by
  classical
  dsimp only
  let D := singleEntryProductDerivative (N:=N) P p hP ζ hζ l
  let C := fun v : EntryIndex k N × Bool=>entryJetMajorant (D v) v.1 L
  have hd := fun (v : EntryIndex k N × Bool) q=>continuous_singleEntryProductDerivative P p hP ζ hζ l v q
  have hp := fun (v : EntryIndex k N × Bool) q=>polynomialBound_singleEntryProductDerivative P p hP ζ hζ l
    entryNormEnvelope entryNormEnvelope_one_le hζrough hrough v q
  choose H hH hHi using fun v : EntryIndex k N × Bool=>
    W.entryJetMajorant_weighted_second_moments N hN v.1 (D v) (hd v) L (2*L+2)
      (fun q _=>hp v q)
  have hDi (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :=
    integrable_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v q
  have hFi (v : EntryIndex k N × Bool) :=
    integrable_coordinate_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough
      norm_le_entryNormEnvelope v (0,0)
  choose rr hr hb using fun v : EntryIndex k N × Bool=>
    W.averaged_entry_cumulant_localized N hN v.1 v.2 L (D v)
      (singleEntryProductJet P p hP ζ hζ l v) (C v) (G v) (C₀ v) (H v) (δ v)
      (entryJetMajorant_nonneg _ (hd v) _ _) (hC₀ v) (hδ v)
      ((continuous_entryJetMajorant _ (hd v) _ _).measurable) (hG v)
      (fun q _=>(hd v q).measurable) (fun q _=>hDi v q) (hFi v)
      (fun y q x=>singleEntryProductDerivative_frozen P p hP ζ hζ l v q y x)
      (fun y x q hq s t hs ht=>by
        rw [singleEntryProductDerivative_frozen P p hP ζ hζ l v q y (⟨s,t⟩:ℂ)]
        exact norm_derivative_le_entryJetMajorant _ (hd v) v.1 L q hq x y s t hs ht)
      (fun q hq=>(hHi v q hq).1) (fun q hq=>(hHi v q hq).2) (hgood v) (hbad v)
  have hrep (v : EntryIndex k N × Bool) (ω : Ω) :
      replaceEntry v.1 (W.entryTuple N ω v.1) (fun j : OtherEntry v.1=>W.entryTuple N ω j)=W.entryTuple N ω :=
    replaceEntry_original (fun j ω=>W.entryTuple N ω j) v.1 ω
  have hprod (v : EntryIndex k N × Bool) (qA qF : ℕ×ℕ) :=
    integrable_singleCoefficientTestProduct P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v qA qF
  refine ⟨H,hH,∑ v,rr v,?_,?_⟩
  · have hc : (∫ ω,∑ v : EntryIndex k N × Bool,
        ((entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*
          (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
            P.physicalResolvent ζ (fun r=>W.X N r ω))*singleTraceProductValue P l (fun r=>W.X N r ω))-
          W.entryCoordinateVariance N v*(physicalScalarTrace (N:ℂ)⁻¹
            (physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω)*
              physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω))*
            singleTraceProductValue P l (fun r=>W.X N r ω))) ∂μ)=
        (∑ v,W.entryCoordinateVariance N v*∫ ω,physicalScalarTrace (N:ℂ)⁻¹
          (physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω))*
          singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ)+
        (∑ v,∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
          ∫ ω,singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ)+∑ v,rr v := by
      apply finite_cumulant_second_order_cancellation
      · intro v
        simpa only [singleEntryProductDerivative_zero,W.hermitianMatricesFromEntries_entryTuple] using hFi v
      · intro v
        simpa only [P.singleEntryCoefficient_first,singleTraceProductJet_value,hrep,
          W.hermitianMatricesFromEntries_entryTuple] using hprod v (if v.2 then (0,1) else (1,0)) (0,0)
      · intro v
        simpa only [P.singleEntryCoefficient_zero,hrep,W.hermitianMatricesFromEntries_entryTuple,
          singleTraceProductDerivative,entryJetObservable] using hprod v (0,0) (if v.2 then (0,1) else (1,0))
      · intro v
        have hh := hr v
        rw [W.entryCumulant_extract_matching N hN v.1 v.2 L hL] at hh
        simpa only [D,singleEntryProductDerivative_zero,singleEntryProductDerivative_first,
          W.hermitianMatricesFromEntries_entryTuple] using hh
    rw [←hc,←integral_neg]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [W.actual_scalar_dyson_coordinate_identity P p hP N hN ζ hζ ω,neg_mul]
    congr 1
    simp only [Finset.sum_mul,sub_mul,mul_assoc]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>hb v))

/-- The same actual identity with a chosen quantitative bound on the canonical
weighted second moments, for uniform remainder estimates. -/
theorem localized_scalar_loop_identity_with_second_moment [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (N : ℕ) (hN : 0<N) (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (L : ℕ) (hL : 1≤L)
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀ S∈l,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))
    (G : (EntryIndex k N × Bool) → Set Ω) (C₀ H δ : (EntryIndex k N × Bool) → ℝ)
    (hC₀ : ∀ v,0≤C₀ v) (hδ : ∀ v,0≤δ v) (hG : ∀ v,MeasurableSet (G v))
    (hgood : ∀ v ω,ω∈G v →
      entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ l v) v.1 L (W.entryTuple N ω)≤C₀ v)
    (hbad : ∀ v,μ (G v)ᶜ≤ENNReal.ofReal (δ v))
    (hHi : ∀ v q,q≤2*L+2 →
      Integrable (fun ω=>(entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ l v) v.1 L
        (W.entryTuple N ω)*‖W.entryTuple N ω v.1‖^q)^2) μ ∧
      (∫ ω,(entryJetMajorant (singleEntryProductDerivative P p hP ζ hζ l v) v.1 L
        (W.entryTuple N ω)*‖W.entryTuple N ω v.1‖^q)^2 ∂μ)≤H v) :
    let X := fun ω r=>W.X N r ω
    let Rz := fun ω=>P.physicalResolvent ζ (X ω)
    let F := fun ω=>singleTraceProductValue P l (X ω)
    let U := fun v : EntryIndex k N × Bool=>physicalEntryDirection P.K v.1 v.2
    let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
    ∃ R : ℂ,
      (∫ ω,(quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (Rz ω))+τ (W.actualCovarianceError P N (Rz ω)*Rz ω))*F ω ∂μ)=
        -((∑ v,W.entryCoordinateVariance N v*∫ ω,τ (U v*Rz ω)*
          singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ)+
          (∑ v,∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
            ∫ ω,singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ)+R) ∧
      ‖R‖≤∑ v,(C₀ v*(Real.sqrt N)⁻¹^(L+2)*W.entryRemainderConstant L+
        (Real.sqrt (H v)*Real.sqrt (δ v))*W.entryExceptionalConstant L) := by
  classical
  dsimp only
  let D := singleEntryProductDerivative (N:=N) P p hP ζ hζ l
  let C := fun v : EntryIndex k N × Bool=>entryJetMajorant (D v) v.1 L
  have hd := fun (v : EntryIndex k N × Bool) q=>continuous_singleEntryProductDerivative P p hP ζ hζ l v q
  have hDi (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :=
    integrable_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v q
  have hFi (v : EntryIndex k N × Bool) :=
    integrable_coordinate_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough
      norm_le_entryNormEnvelope v (0,0)
  choose rr hr hb using fun v : EntryIndex k N × Bool=>
    W.averaged_entry_cumulant_localized N hN v.1 v.2 L (D v)
      (singleEntryProductJet P p hP ζ hζ l v) (C v) (G v) (C₀ v) (H v) (δ v)
      (entryJetMajorant_nonneg _ (hd v) _ _) (hC₀ v) (hδ v)
      ((continuous_entryJetMajorant _ (hd v) _ _).measurable) (hG v)
      (fun q _=>(hd v q).measurable) (fun q _=>hDi v q) (hFi v)
      (fun y q x=>singleEntryProductDerivative_frozen P p hP ζ hζ l v q y x)
      (fun y x q hq s t hs ht=>by
        rw [singleEntryProductDerivative_frozen P p hP ζ hζ l v q y (⟨s,t⟩:ℂ)]
        exact norm_derivative_le_entryJetMajorant _ (hd v) v.1 L q hq x y s t hs ht)
      (fun q hq=>(hHi v q hq).1) (fun q hq=>(hHi v q hq).2) (hgood v) (hbad v)
  have hrep (v : EntryIndex k N × Bool) (ω : Ω) :
      replaceEntry v.1 (W.entryTuple N ω v.1) (fun j : OtherEntry v.1=>W.entryTuple N ω j)=W.entryTuple N ω :=
    replaceEntry_original (fun j ω=>W.entryTuple N ω j) v.1 ω
  have hprod (v : EntryIndex k N × Bool) (qA qF : ℕ×ℕ) :=
    integrable_singleCoefficientTestProduct P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v qA qF
  refine ⟨∑ v,rr v,?_,?_⟩
  · have hc : (∫ ω,∑ v : EntryIndex k N × Bool,
        ((entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*
          (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
            P.physicalResolvent ζ (fun r=>W.X N r ω))*singleTraceProductValue P l (fun r=>W.X N r ω))-
          W.entryCoordinateVariance N v*(physicalScalarTrace (N:ℂ)⁻¹
            (physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω)*
              physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω))*
            singleTraceProductValue P l (fun r=>W.X N r ω))) ∂μ)=
        (∑ v,W.entryCoordinateVariance N v*∫ ω,physicalScalarTrace (N:ℂ)⁻¹
          (physicalEntryDirection P.K v.1 v.2*P.physicalResolvent ζ (fun r=>W.X N r ω))*
          singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ)+
        (∑ v,∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
          ∫ ω,singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ)+∑ v,rr v := by
      apply finite_cumulant_second_order_cancellation
      · intro v
        simpa only [singleEntryProductDerivative_zero,W.hermitianMatricesFromEntries_entryTuple] using hFi v
      · intro v
        simpa only [P.singleEntryCoefficient_first,singleTraceProductJet_value,hrep,
          W.hermitianMatricesFromEntries_entryTuple] using hprod v (if v.2 then (0,1) else (1,0)) (0,0)
      · intro v
        simpa only [P.singleEntryCoefficient_zero,hrep,W.hermitianMatricesFromEntries_entryTuple,
          singleTraceProductDerivative,entryJetObservable] using hprod v (0,0) (if v.2 then (0,1) else (1,0))
      · intro v
        have hh := hr v
        rw [W.entryCumulant_extract_matching N hN v.1 v.2 L hL] at hh
        simpa only [D,singleEntryProductDerivative_zero,singleEntryProductDerivative_first,
          W.hermitianMatricesFromEntries_entryTuple] using hh
    rw [←hc,←integral_neg]
    apply integral_congr_ae
    filter_upwards [] with ω
    rw [W.actual_scalar_dyson_coordinate_identity P p hP N hN ζ hζ ω,neg_mul]
    congr 1
    simp only [Finset.sum_mul,sub_mul,mul_assoc]
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _=>hb v))

end WignerInput
end PolynomialWigner
