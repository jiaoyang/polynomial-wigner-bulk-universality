import PolynomialWigner_Paper.Guard

noncomputable section
open Matrix MeasureTheory Filter
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S₀ : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S₀.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000

variable {n : ℕ}

def rawSD (P : Pencil k d) (W : WignerInput k β Ω μ) (E : ℝ) (b : BoundaryData d)
    (N : ℕ) (w : ℂ) (v : Fin n → ℂ) (ω : Ω) :=
  W.correctedScalarLoopExpression P (guardedSpectralParameter N E b.sigma w) (b.sigma:ℂ)
    (fun j => microscopicScalarTrace d N E b.sigma (b.U 0 0).re (v j)) (fun i => W.X N i ω)

include hr in
theorem correctedUniform (hreal : β = .one → RealCoefficients p)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀ w ∈ K, w.im ≠ 0) (c : ℝ) (hc : c < 1/2) :
    ∀ᶠ N in atTop, ∀ w ∈ K, ∀ v : Fin n → ℂ, (∀ j, v j ∈ K) →
      Integrable (rawSD P W E b N w v) μ ∧
      ‖∫ ω, rawSD P W E b N w v ω ∂μ‖ ≤ (N:ℝ)^(-c) := by
  by_cases he : K.Nonempty
  case neg => exact Eventually.of_forall fun _ w hw => (he ⟨w,hw⟩).elim
  letI : Nonempty K := he.to_subtype
  suffices h : ∀ᶠ N in atTop, ∀ u : K × (Fin n → K),
      Integrable (rawSD P W E b N u.1 (fun j => u.2 j)) μ ∧
      ‖∫ ω, rawSD P W E b N u.1 (fun j => u.2 j) ω ∂μ‖ ≤ (N:ℝ)^(-c) by
    filter_upwards [h] with N hN w hw v hv
    exact hN (⟨w,hw⟩,fun j => ⟨v j,hv j⟩)
  apply eventually_forall_of_all_sequences
  intro v
  let σ := b.sigma
  let U := (b.U 0 0).re
  let d := Fintype.card κ
  have hσ : σ ≠ 0 := (sigmaPos b).ne'
  have hG : ∀s : Option (Fin n),StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E σ
        (s.elim (v N).1 (fun j=>(v N).2 j))) (fun r=>W.X N r ω))⁻¹‖) (fun _=>1) :=
    by
      rintro (_|j)
      · exact microDom S₀ hp W E hr K hK hoff (fun N => (v N).1)
      exact microDom S₀ hp W E hr K hK hoff (fun N => (v N).2 j)
  let ζ := fun N=>guardedSpectralParameter N E σ (v N).1
  let S := fun N j=>microscopicScalarTrace d N E σ U ((v N).2 j)
  let z := fun (s : Option (Fin n)) N=>guardedSpectralParameter N E σ (s.elim (v N).1 (fun j=>(v N).2 j))
  have hζ (N : ℕ) : (ζ N).im≠0 := guardedSpectralParameter_im_ne N E σ _
  obtain ⟨M,hM,hMm,hMsd,hMG⟩ := W.exists_single_resolvent_entry_budget P p (S₀.realizes hp)
    z (fun s N=>guardedSpectralParameter_im_ne N E σ _) hG
  obtain ⟨C,hC,r,hrough⟩ := guardGrowth S₀ hp E σ hσ K hK hoff
    (fun (s : Option (Fin n)) N=>s.elim (v N).1 (fun j=>(v N).2 j))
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
  have hsym : ∀ N, 0<N → W.SymmetricAt P N (S N) := by
    intro N _ hβ ω j r
    exact projectedSymmetry S₀ (fun i => W.X N i ω) hp (W.hermitian N · ω)
      (hreal hβ) (fun i a b => Complex.conj_eq_iff_im.mpr (W.real_entries hβ N i ω a b))
      (S N j).hz r
  have hmean := W.paperMeanRate P p (S₀.realizes hp) ζ hζ (σ:ℂ) S
    hsym (fun _ _=>rfl) (fun _ _=>rfl) C Ck B r hC hCk hBnonneg
    hKentries hB hshift hζR hSR M hM hMm hMsd hζG hSG c hc
  exact hmean

#print axioms correctedUniform
end PolynomialWigner.Paper45
