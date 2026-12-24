import PolynomialWigner.ActualMicroscopicHierarchy
import PolynomialWigner.GenericDeterministicData

/-! Actual microscopic expectation estimates for arbitrary deterministic
Schur data, using only realization and uniform polynomial inverse growth. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 800000
theorem GenericDeterministicData.microscopic_inverse_growth
    {k d : ℕ} {p : NCPolynomial k} {hp : SelfAdjointPolynomial p}
    {P : Pencil k d} {D : DysonData P} (A : GenericDeterministicData p hp P D)
    {ι : Type*} [Fintype ι] (E σ : ℝ) (hσ : σ≠0)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0) (v : ι → ℕ → K) :
    ∃ C : ℝ,0 ≤ C ∧ ∃r : ℕ,∀N,0<N →∀z : EntryIndex k N → ℂ,∀s i j,
      ‖((P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) i j‖≤
        C*((N:ℝ)*entryNormEnvelope z)^r := by
  obtain ⟨Z,B,hZ,hB,_,hb⟩ := compact_guardedSpectralParameter_bounds E σ hσ K hK hoff
  have hg (s : ι) := A.uniform_inverse_growth
    (fun N=>guardedSpectralParameter N E σ (v s N))
    (fun N=>guardedSpectralParameter_im_ne N E σ (v s N)) B hB 1
    (fun N hN=>by simpa only [pow_one] using hb N hN (v s N) (v s N).property)
  obtain ⟨C,hC,r,hr⟩ := uniformEntryBound_finite_family
    (fun s N (z : EntryIndex k N → ℂ)=>
      (P.evaluate (guardedSpectralParameter N E σ (v s N)) (hermitianMatricesFromEntries z))⁻¹) hg
  exact ⟨C,hC,r,fun N hN z s i j=>hr s N hN z i j⟩


namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem generic_microscopic_loop_expectation_rate {d n : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (P : Pencil k d) (D : DysonData P)
    (A : GenericDeterministicData p hp P D) (L : SpectralRealization W p)
    (E σ U : ℝ) (hσ : σ≠0) (c₀ : ℂ) (hc₀ : c₀≠0)
    (hK₀real : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hKreal : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀w∈K,w.im≠0)
    (v : ℕ → K × (Fin n → K))
    (hG : ∀s : Option (Fin n),StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E σ
        (s.elim (v N).1 (fun j=>(v N).2 j))) (fun r=>W.X N r ω))⁻¹‖) (fun _=>1))
    (hs : ∀j,StochasticallyDominated μ (fun N ω=>
      ‖microscopicResolvent (scaledParticles L E σ N ω) (U/σ) ((v N).2 j)‖) (fun _=>1))
    (hQ : StochasticallyDominated μ (fun N ω=>
      ‖quadraticDefect (d+1) (P.constant (guardedSpectralParameter N E σ (v N).1)) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E σ (v N).1)
          (fun r=>W.X N r ω)))-
        c₀*(microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (v N).1^2+1)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hT : β=.one → StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction (P.physicalResolvent (guardedSpectralParameter N E σ (v N).1)
        (fun r=>W.X N r ω))-c₀*resolventDerivative (scaledParticles L E σ N ω) (v N).1‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hI : ∀j,StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ)
        (P.physicalResolvent (guardedSpectralParameter N E σ (v N).1) (fun r=>W.X N r ω))
        (P.physicalResolvent (guardedSpectralParameter N E σ ((v N).2 j)) (fun r=>W.X N r ω))-
        c₀*(2/β.value)*interaction (scaledParticles L E σ N ω) (v N).1 ((v N).2 j)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (c : ℝ) (hc : c<1/6) :
    ∀ᶠ N in atTop,
      ‖∫ω,loopIntegrand β (scaledParticles L E σ N ω) (U/σ)
        (v N).1 (fun j=>(v N).2 j) ∂μ‖≤(2*‖c₀‖⁻¹)*(N:ℝ)^(-c) := by
  let ζ := fun N=>guardedSpectralParameter N E σ (v N).1
  let S := fun N j=>microscopicScalarTrace d N E σ U ((v N).2 j)
  let F := fun N ω=>W.correctedScalarLoopExpression P (ζ N) (σ:ℂ) (S N) (fun r=>W.X N r ω)
  let x := scaledParticles L E σ
  let w := fun N=>((v N).1:ℂ)
  let aux := fun N j=>((v N).2 j:ℂ)
  let z := fun (s : Option (Fin n)) N=>guardedSpectralParameter N E σ (s.elim (v N).1 (fun j=>(v N).2 j))
  have hζ (N : ℕ) : (ζ N).im≠0 := guardedSpectralParameter_im_ne N E σ _
  obtain ⟨M,hM,hMm,hMsd,hMG⟩ := W.exists_single_resolvent_entry_budget P p A.realizes
    z (fun s N=>guardedSpectralParameter_im_ne N E σ _) hG
  obtain ⟨C,hC,r,hrough⟩ := A.microscopic_inverse_growth E σ hσ K hK hoff
    (fun (s : Option (Fin n)) N=>s.elim (v N).1 (fun j=>(v N).2 j))
  obtain ⟨Z,_,hZ,_,hζbound,_⟩ := compact_guardedSpectralParameter_bounds E σ hσ K hK hoff
  let B := ‖(σ:ℂ)⁻¹‖*(∑a,∑b,‖distinguished d a b‖)+‖((U/σ:ℝ):ℂ)‖
  have hBnonneg : 0≤B := by dsimp [B]; positivity
  have hB (N : ℕ) (j : Fin n) : ‖(S N j).scale‖*(∑a,∑b,‖(S N j).B a b‖)≤B := by
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hshift (N : ℕ) (j : Fin n) : ‖(S N j).shift‖≤B := by
    change ‖-((U/σ:ℝ):ℂ)‖≤B
    rw [norm_neg]
    exact le_add_of_nonneg_left (by positivity)
  let Ck := ∑r,‖P.K r‖
  have hCk : 0≤Ck := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hKentries (r : Fin k) (i j : Fin (d+1)) : ‖P.K r i j‖≤Ck := by
    exact ((norm_le_pi_norm (P.K r i) j).trans (norm_le_pi_norm (P.K r) i)).trans
      (Finset.single_le_sum (f:=fun r : Fin k=>‖P.K r‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ r))
  have hζR : ∀N,0<N →∀(t : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries t))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope t)^r :=
    fun N hN t i j=>hrough N hN t none i j
  have hSR : ∀N,0<N →∀(t : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries t))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope t)^r :=
    fun N hN t s i j=>hrough N hN t (some s) i j
  have hζG : ∀N,0<N →∀ω i j,
      ‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω :=
    fun N _ ω i j=>hMG N ω none i j
  have hSG : ∀N,0<N →∀ω s i j,
      ‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω :=
    fun N _ ω s i j=>hMG N ω (some s) i j
  have hmean := W.corrected_scalar_loop_mean_rate P p A.realizes ζ hζ (σ:ℂ) S
    hK₀real hKreal (fun _ _=>rfl) (fun _ _=>rfl) C Ck B r hC hCk hBnonneg
    hKentries hB hshift hζR hSR M hM hMm hMsd hζG hSG c (by linarith)
  have hvalue : ∀ᶠ N in atTop,∀ω j,(S N j).matrixValue P (fun r=>W.X N r ω)=
      microscopicResolvent (x N ω) (U/σ) (aux N j) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro ω j
    rw [microscopicScalarTrace_matrixValue P p hp A.realizes _ (fun r=>W.hermitian N r ω)
      E σ U _ (by omega) hσ (hoff _ ((v N).2 j).property)]
    exact L.microscopicResolvent_canonical hp N ω E σ (U/σ) _
  have herr := W.corrected_scalar_error_stochasticallyDominated P ζ (σ:ℂ) S x (U/σ) w aux c₀
    hvalue hQ hT hI hs M hM hMsd
    (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hζG N (by omega))
    (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hSG N (by omega))
  obtain ⟨CF,hCF,t,hFmoment⟩ := W.correctedScalarLoopExpression_second_moment P p A.realizes
    (σ:ℂ) ζ hζ S C Z B r hZ hBnonneg (fun N=>hζbound N _ (v N).1.property)
    hB hshift hζR hSR
  have hFm : ∀ᶠ N in atTop,Measurable (F N) ∧ Integrable (fun ω=>‖F N ω‖^2) μ ∧
      (∫ω,‖F N ω‖^2 ∂μ)≤CF*(N:ℝ)^(t:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Real.rpow_natCast] using hFmoment N (by omega)
  obtain ⟨CL,hCL,hLm⟩ := compact_loopIntegrand_rough_second_moment (μ:=μ) β x
    (measurable_scaledParticles L E σ) (U/σ) K hK hoff v
  have hLm' : ∀ᶠ N in atTop,
      Measurable (fun ω=>loopIntegrand β (x N ω) (U/σ) (w N) (aux N)) ∧
      Integrable (fun ω=>‖loopIntegrand β (x N ω) (U/σ) (w N) (aux N)‖^2) μ ∧
      (∫ω,‖loopIntegrand β (x N ω) (U/σ) (w N) (aux N)‖^2 ∂μ)≤CL*(N:ℝ)^((2*(n+3):ℕ):ℝ) := by
    simpa only [Real.rpow_natCast] using hLm
  have hem := rough_second_moment_sub F
    (fun N ω=>loopIntegrand β (x N ω) (U/σ) (w N) (aux N)) c₀
    t (2*(n+3):ℕ) CF CL hCF hCL hFm hLm'
  have herr' : StochasticallyDominated μ
      (fun N ω=>‖F N ω-c₀*loopIntegrand β (x N ω) (U/σ) (w N) (aux N)‖)
      (fun N=>(N:ℝ)^(-(1/6:ℝ))) := by
    simpa only [neg_div] using herr
  have hemean := herr'.norm_integral_rate_one (c:=1/6) (c':=c) (by positivity) hem hc
  filter_upwards [hmean,hemean] with N hFN hEN
  have hLi := integrable_loopIntegrand (μ:=μ) (measurable_scaledParticles L E σ N) β (U/σ)
    (hoff _ (v N).1.property) (fun j=>((v N).2 j:ℂ)) (fun j=>hoff _ ((v N).2 j).property)
  calc
    _ ≤ ‖c₀‖⁻¹*((N:ℝ)^(-c)+(N:ℝ)^(-c)) :=
      norm_integral_of_scalar_reduction hc₀ hFN.1 hLi hFN.2 hEN.2
    _ = _ := by ring

end WignerInput

end PolynomialWigner
