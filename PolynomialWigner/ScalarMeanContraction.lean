import PolynomialWigner.ScalarMeanExpectation
import PolynomialWigner.RealResolventTraceSymmetry
import PolynomialWigner.ScalarLoopCorrection

/-! The exact expectation-level contraction of the scalar cumulant identity.
All integrability statements follow from actual resolvent polynomial growth
and Wigner entry moments. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ)

 theorem correctedScalarLoopExpression_eq_coordinate_source {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (hK₀ : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹) (ω : Ω) :
    W.correctedScalarLoopExpression P ζ σ S (fun r=>W.X N r ω)=
      let G := P.physicalResolvent ζ (fun r=>W.X N r ω)
      (quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G)+
        physicalScalarTrace (N:ℂ)⁻¹ (W.actualCovarianceError P N G*G))*
          singleTraceProductValue P (List.ofFn S) (fun r=>W.X N r ω)+
      ∑v : EntryIndex k N × Bool,W.entryCoordinateVariance N v*
        (physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*G)*
          singleTraceProductDerivative P p hP (List.ofFn S) v (W.entryTuple N ω)) := by
  dsimp only
  simp_rw [←mul_assoc]
  rw [W.singleTraceProductDerivative_interaction_actual P p hP hN hK₀ hK ζ σ S hB hscale ω,
    W.scalar_covariance_error_channels]
  simp only [correctedScalarLoopExpression,scalarLoopDiagonalExpression,scalarLoopExpression,
    singleTraceProductValue,List.map_ofFn,List.prod_ofFn,Function.comp_def,add_mul,Finset.sum_add_distrib]
  ring

 theorem integrable_scalarLoop_source_and_test [IsProbabilityMeasure μ] {d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀S∈l,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹)) :
    (Integrable (fun ω=>
      let G := P.physicalResolvent ζ (fun r=>W.X N r ω)
      (quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ G)+
        physicalScalarTrace (N:ℂ)⁻¹ (W.actualCovarianceError P N G*G))*
          singleTraceProductValue P l (fun r=>W.X N r ω)) μ) ∧
    (∀v : EntryIndex k N × Bool,Integrable (fun ω=>
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (fun r=>W.X N r ω))*
      singleTraceProductDerivative P p hP l v (W.entryTuple N ω)) μ) := by
  let G := fun ω=>P.physicalResolvent ζ (fun r=>W.X N r ω)
  let F := fun ω=>singleTraceProductValue P l (fun r=>W.X N r ω)
  let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
  let U := fun v : EntryIndex k N × Bool=>physicalEntryDirection P.K v.1 v.2
  have hrep (v : EntryIndex k N × Bool) (ω : Ω) :
      replaceEntry v.1 (W.entryTuple N ω v.1) (fun j : OtherEntry v.1=>W.entryTuple N ω j)=W.entryTuple N ω :=
    replaceEntry_original (fun j ω=>W.entryTuple N ω j) v.1 ω
  have hprod (v : EntryIndex k N × Bool) (qA qF : ℕ×ℕ) :=
    integrable_singleCoefficientTestProduct P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v qA qF
  have hcoord (v : EntryIndex k N × Bool) : Integrable (fun ω=>
      (entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*(τ (U v*G ω)*F ω)) μ := by
    have hh := integrable_coordinate_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N)
      (W.measurable_entryTuple N) entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N)
      hζrough hrough norm_le_entryNormEnvelope v (0,0)
    simpa only [singleEntryProductDerivative_zero,W.hermitianMatricesFromEntries_entryTuple] using hh
  have hword (v : EntryIndex k N × Bool) : Integrable (fun ω=>τ (U v*G ω*U v*G ω)*F ω) μ := by
    simpa only [P.singleEntryCoefficient_first,singleTraceProductJet_value,hrep,
      W.hermitianMatricesFromEntries_entryTuple] using hprod v (if v.2 then (0,1) else (1,0)) (0,0)
  constructor
  · have hh := integrable_finset_sum Finset.univ (fun v _=>(hcoord v).sub ((hword v).const_mul (W.entryCoordinateVariance N v)))
    apply hh.neg.congr
    filter_upwards [] with ω
    dsimp only
    rw [W.actual_scalar_dyson_coordinate_identity P p hP N hN ζ hζ ω]
    simp only [Pi.neg_apply,Pi.sub_apply,neg_mul,Finset.sum_mul,sub_mul,mul_assoc,G,F,τ,U]
  · intro v
    simpa only [P.singleEntryCoefficient_zero,hrep,W.hermitianMatricesFromEntries_entryTuple,
      singleTraceProductDerivative,entryJetObservable] using hprod v (0,0) (if v.2 then (0,1) else (1,0))

 theorem actualScalarLoopMean_eq_integral_corrected [IsProbabilityMeasure μ] {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (hK₀ : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (ζ σ : ℂ) (hζ : ζ.im≠0) (S : Fin n → SingleResolventTraceData d)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹)
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀j,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate (S j).z (hermitianMatricesFromEntries z))⁻¹)) :
    W.actualScalarLoopMean P p hP N ζ (List.ofFn S)=
      ∫ω,W.correctedScalarLoopExpression P ζ σ S (fun r=>W.X N r ω) ∂μ := by
  have hl : ∀T∈List.ofFn S,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate T.z (hermitianMatricesFromEntries z))⁻¹) := by
    intro T hT
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hT
    exact hrough j
  obtain ⟨hsource,htest⟩ := W.integrable_scalarLoop_source_and_test P p hP hN ζ hζ (List.ofFn S) hζrough hl
  have hs := integrable_finset_sum Finset.univ (fun v _=>(htest v).const_mul (W.entryCoordinateVariance N v))
  unfold actualScalarLoopMean
  dsimp only
  simp_rw [←integral_const_mul]
  rw [←integral_finset_sum _ (fun v _=>(htest v).const_mul (W.entryCoordinateVariance N v)),←integral_add hsource hs]
  apply integral_congr_ae
  filter_upwards [] with ω
  exact (W.correctedScalarLoopExpression_eq_coordinate_source P p hP hN hK₀ hK ζ σ S hB hscale ω).symm

 theorem integrable_correctedScalarLoopExpression [IsProbabilityMeasure μ] {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (hK₀ : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hK : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (ζ σ : ℂ) (hζ : ζ.im≠0) (S : Fin n → SingleResolventTraceData d)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹)
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀j,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate (S j).z (hermitianMatricesFromEntries z))⁻¹)) :
    Integrable (fun ω=>W.correctedScalarLoopExpression P ζ σ S (fun r=>W.X N r ω)) μ := by
  have hl : ∀T∈List.ofFn S,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate T.z (hermitianMatricesFromEntries z))⁻¹) := by
    intro T hT
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hT
    exact hrough j
  obtain ⟨hsource,htest⟩ := W.integrable_scalarLoop_source_and_test P p hP hN ζ hζ (List.ofFn S) hζrough hl
  have hs := integrable_finset_sum Finset.univ (fun v _=>(htest v).const_mul (W.entryCoordinateVariance N v))
  apply (hsource.add hs).congr
  filter_upwards [] with ω
  exact (W.correctedScalarLoopExpression_eq_coordinate_source P p hP hN hK₀ hK ζ σ S hB hscale ω).symm

end WignerInput
end PolynomialWigner
