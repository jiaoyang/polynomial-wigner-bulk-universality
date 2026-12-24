import PolynomialWigner.LocalizedSingleLoop
import PolynomialWigner.SingleProductUniformGrowth
import PolynomialWigner.MicroscopicReplacementBudget
import PolynomialWigner.SummedLocalizedRemainder

/-! The actual scalar cumulant Taylor remainder is smaller than every
inverse power. Only original microscopic one-resolvent bounds and uniform
rough inverse growth are inputs. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

def actualScalarCumulantResidual {d : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (N : ℕ) (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d)) (L : ℕ) : ℂ := by
  classical
  let G := fun ω=>P.physicalResolvent ζ (fun r=>W.X N r ω)
  let F := fun ω=>singleTraceProductValue P l (fun r=>W.X N r ω)
  let U := fun v : EntryIndex k N × Bool=>physicalEntryDirection P.K v.1 v.2
  let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
  exact -(∫ ω,(quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ (G ω))+
      τ (W.actualCovarianceError P N (G ω)*G ω))*F ω ∂μ) -
    (∑ v,W.entryCoordinateVariance N v*∫ ω,τ (U v*G ω)*
      singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ) -
    (∑ v,∑ q∈cumulantNonlinearOrders L,W.entryCumulantCoefficient N v.1 v.2 q*
      ∫ ω,singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ)

/-- Actual inverse differentiation, replacement stability, entry tails,
conditioning, and weighted moments are proved internally. The good-event
loss is selected after truncation, so no order-dependent N-loss survives. -/
theorem actual_scalar_cumulant_remainder_negligible [IsProbabilityMeasure μ]
    {d : ℕ} {ι : Type*} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (D : ℕ) (C K B : ℝ) (r : ℕ) (hC : 0≤C) (hK : 0≤K) (hBnonneg : 0≤B)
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
    (hG : ∀ N,0<N →∀ ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω) :
    let L := 2*(D+3)
    ∀ᶠ N in atTop,
      ‖W.actualScalarCumulantResidual P p hP N (ζ N) (hζ N) (l.map (S N)) L‖≤((N:ℝ)^D)⁻¹ := by
  let L := 2*(D+3)
  obtain ⟨ε,A,hε,hA,hscale⟩ := singleProductTaylorBudget_microscopic_scale d l L K B hK
  obtain ⟨A',hA',s,hgrowth⟩ := singleEntryProductMajorant_uniform_growth P p hP ζ hζ S l L C K B r
    hK hBnonneg hKentries hB hshift hζrough hrough
  let O := fun N=>{ω | M N ω≤(N:ℝ)^ε}∩W.entryDiskEvent N (quarterEntryCutoff N)
  let δ := fun N=>μ.real (O N)ᶜ
  let Cmaj := fun N (v : EntryIndex k N × Bool)=>
    entryJetMajorant (singleEntryProductDerivative P p hP (ζ N) (hζ N) (l.map (S N)) v) v.1 L
  let Hconst := A'^2*(((k:ℝ)+1)^(2*(s+(2*L+2)))*(1+(k:ℝ)*W.entryMomentConstant (2*(s+(2*L+2)))))
  let b := 3*s+2*(2*L+2)+1
  have hHconst : 0≤Hconst := by
    have hc := W.entryMomentConstant_nonneg (2*(s+(2*L+2)))
    dsimp [Hconst]
    positivity
  have hCm : ∀ N v,Measurable (Cmaj N v) := fun N v=>
    (continuous_entryJetMajorant _ (fun q=>continuous_singleEntryProductDerivative P p hP
      (ζ N) (hζ N) (l.map (S N)) v q) v.1 L).measurable
  have hCmaj : ∀ N v z,0≤Cmaj N v z := fun N v=>
    entryJetMajorant_nonneg _ (fun q=>continuous_singleEntryProductDerivative P p hP
      (ζ N) (hζ N) (l.map (S N)) v q) v.1 L
  have hsecond := W.uniform_majorant_second_moments Cmaj hCmaj hCm A' s (2*L+2) hA' hgrowth
  have hOm (N : ℕ) : MeasurableSet (O N) :=
    (measurableSet_le (hMm N) measurable_const).inter (W.measurableSet_entryDiskEvent N _)
  have htail (q : ℕ) : ∀ᶠ N in atTop,δ N≤((N:ℝ)^q)⁻¹ :=
    W.quarterDisk_intersect_stochastic_tail M hM hMsd ε hε q
  apply summed_localized_remainder_arbitrarily_small k 0 b D A Hconst
    (W.entryRemainderConstant L) (W.entryExceptionalConstant L)
    (fun _=>A) (fun N=>Hconst*(N:ℝ)^(2*b)) δ
    (fun N=>‖W.actualScalarCumulantResidual P p hP N (ζ N) (hζ N) (l.map (S N)) L‖)
    hA hHconst (W.entryRemainderConstant_nonneg L) (W.entryExceptionalConstant_nonneg L)
    (fun _=>hA) (fun _=>by positivity) (fun _ _=>by simp)
    (Eventually.of_forall fun _=>le_rfl) htail
  filter_upwards [hscale,eventually_ge_atTop 1] with N hsc hN
  have hNpos : 0<N := by omega
  have hζR := normPolynomialBound_of_entry_bound _ C r hC (hζrough N hNpos)
  have hSR : ∀ T∈l.map (S N),NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate T.z (hermitianMatricesFromEntries z))⁻¹) := by
    intro T hT
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hT
    exact normPolynomialBound_of_entry_bound _ C r hC (fun z a b=>hrough N hNpos z i a b)
  obtain ⟨R,hR,hrem⟩ := W.localized_scalar_loop_identity_with_second_moment P p hP N hNpos
    (ζ N) (hζ N) (l.map (S N)) L (by dsimp [L]; omega) hζR hSR
    (fun _=>O N) (fun _=>A) (fun _=>Hconst*(N:ℝ)^(2*b)) (fun _=>δ N)
    (fun _=>hA) (fun _=>ENNReal.toReal_nonneg) (fun _=>hOm N)
    (by
      intro v ω hω
      apply (singleEntryProductMajorant_bound_of_original P p hP (ζ N) (hζ N) (S N) l L v (W.entryTuple N ω)
        ((N:ℝ)^ε) K B (quarterEntryCutoff N) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hK
        (by dsimp [quarterEntryCutoff]; positivity) hNpos hKentries (hB N) (hshift N)
        (by intro i j; rw [W.hermitianMatricesFromEntries_entryTuple]; exact (hζG N hNpos ω i j).trans hω.1)
        (by intro i a b; rw [W.hermitianMatricesFromEntries_entryTuple]; exact (hG N hNpos ω i a b).trans hω.1)
        (hω.2 v.1) hsc.1 hsc.2.1).trans hsc.2.2)
    (by intro v; simp only [δ,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact le_rfl)
    (hsecond N hNpos)
  have he : W.actualScalarCumulantResidual P p hP N (ζ N) (hζ N) (l.map (S N)) L=R := by
    unfold actualScalarCumulantResidual
    dsimp only at hR ⊢
    rw [hR]
    ring
  rw [he]
  apply hrem.trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [L,Nat.zero_add]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N)
  have hRC := W.entryRemainderConstant_nonneg L
  have hEC := W.entryExceptionalConstant_nonneg L
  positivity

end WignerInput
end PolynomialWigner
