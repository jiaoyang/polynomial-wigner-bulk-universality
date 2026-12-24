import PolynomialWigner_Paper.ProjectedSymmetry

/-! Adapted from RealResolventTraceSymmetry, ScalarMeanContraction and
CorrectedScalarMean. The hypothesis concerns only the projected trace. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ)

def SymmetricAt {d n : ℕ} (P : Pencil k d) (N : ℕ) (S : Fin n → SingleResolventTraceData d) :=
  β = .one → ∀ (ω : Ω) j r,
    let G := P.physicalResolvent (S j).z (fun i => W.X N i ω)
    let A := P.internalTraceMatrix r (G*physicalLift (distinguished d)*G)
    A.transpose = A

 theorem paperInteraction {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (hsym : W.SymmetricAt P N S)
    (hB : ∀j,(S j).B=distinguished d) (hscale : ∀j,(S j).scale=σ⁻¹) (ω : Ω) :
    (∑v : EntryIndex k N × Bool,W.entryCoordinateVariance N v*
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (fun r=>W.X N r ω))*
      singleTraceProductDerivative P p hP (List.ofFn S) v (W.entryTuple N ω))=
    ∑j,(P.scalarInteraction β σ (P.physicalResolvent ζ (fun r=>W.X N r ω))
        (P.physicalResolvent (S j).z (fun r=>W.X N r ω))+
      W.scalarInteractionDiagonalCorrection P σ (P.physicalResolvent ζ (fun r=>W.X N r ω))
        (P.physicalResolvent (S j).z (fun r=>W.X N r ω)))*
      excludedProduct (fun i=>(S i).matrixValue P (fun r=>W.X N r ω)) j := by
  have hh := W.singleTraceProductDerivative_interaction P p hP hN ζ σ S hB hscale (W.entryTuple N ω)
    (fun hβ j r=>by
      rw [W.hermitianMatricesFromEntries_entryTuple]
      exact hsym hβ ω j r)
  simpa only [W.hermitianMatricesFromEntries_entryTuple] using hh

 theorem paperCoordinateSource {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ σ : ℂ) (S : Fin n → SingleResolventTraceData d)
    (hsym : W.SymmetricAt P N S)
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
  rw [W.paperInteraction P p hP hN ζ σ S hsym hB hscale ω,
    W.scalar_covariance_error_channels]
  simp only [correctedScalarLoopExpression,scalarLoopDiagonalExpression,scalarLoopExpression,
    singleTraceProductValue,List.map_ofFn,List.prod_ofFn,Function.comp_def,add_mul,Finset.sum_add_distrib]
  ring

 theorem paperMeanIdentity [IsProbabilityMeasure μ] {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ σ : ℂ) (hζ : ζ.im≠0) (S : Fin n → SingleResolventTraceData d)
    (hsym : W.SymmetricAt P N S)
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
  exact (W.paperCoordinateSource P p hP hN ζ σ S hsym hB hscale ω).symm

 theorem paperIntegral [IsProbabilityMeasure μ] {d N n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N)
    (ζ σ : ℂ) (hζ : ζ.im≠0) (S : Fin n → SingleResolventTraceData d)
    (hsym : W.SymmetricAt P N S)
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
  exact (W.paperCoordinateSource P p hP hN ζ σ S hsym hB hscale ω).symm

theorem paperMeanRate [IsProbabilityMeasure μ]
    {d n : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (σ : ℂ) (S : ℕ → Fin n → SingleResolventTraceData d)
    (hsym : ∀ N, 0 < N → W.SymmetricAt P N (S N))
    (hSB : ∀N j,(S N j).B=distinguished d) (hscale : ∀N j,(S N j).scale=σ⁻¹)
    (C K B : ℝ) (r : ℕ) (hC : 0≤C) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (M : ℕ → Ω → ℝ) (hM : ∀ N ω,0≤M N ω) (hMm : ∀ N,Measurable (M N))
    (hMsd : StochasticallyDominated μ M (fun _=>1))
    (hζG : ∀ N,0<N →∀ ω i j,‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (hG : ∀ N,0<N →∀ ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (c : ℝ) (hc : c<1/2) :
    ∀ᶠ N in atTop,
      Integrable (fun ω=>W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)) μ ∧
      ‖∫ω,W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω) ∂μ‖≤(N:ℝ)^(-c) := by
  have hb := W.actual_scalar_loop_mean_rate P p hP ζ hζ S (List.ofFn (fun j : Fin n=>j))
    C K B r hC hK hBnonneg hKentries hB hshift hζrough hrough M hM hMm hMsd hζG hG c hc
  filter_upwards [hb,eventually_ge_atTop 1] with N hbN hN
  have hNpos : 0<N := by omega
  have hζR := normPolynomialBound_of_entry_bound _ C r hC (hζrough N hNpos)
  have hSR (j : Fin n) : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate (S N j).z (hermitianMatricesFromEntries z))⁻¹) :=
    normPolynomialBound_of_entry_bound _ C r hC (fun z a b=>hrough N hNpos z j a b)
  refine ⟨W.paperIntegral P p hP hNpos
    (ζ N) σ (hζ N) (S N) (hsym N hNpos) (hSB N) (hscale N) hζR hSR,?_⟩
  rw [←W.paperMeanIdentity P p hP hNpos
    (ζ N) σ (hζ N) (S N) (hsym N hNpos) (hSB N) (hscale N) hζR hSR]
  simpa only [List.map_ofFn,Function.comp_def] using hbN

#print axioms paperMeanRate
end WignerInput
end PolynomialWigner
