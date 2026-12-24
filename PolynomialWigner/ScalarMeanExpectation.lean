import PolynomialWigner.MicroscopicScalarRemainder
import PolynomialWigner.SingleHigherExpectation

/-! The actual second-order scalar loop equation has a vanishing mean,
with an explicit rate below N⁻¹/² and no assumed cumulant or moment bound. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

def actualScalarLoopMean {d : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (N : ℕ) (ζ : ℂ) (l : List (SingleResolventTraceData d)) : ℂ := by
  classical
  let G := fun ω=>P.physicalResolvent ζ (fun r=>W.X N r ω)
  let F := fun ω=>singleTraceProductValue P l (fun r=>W.X N r ω)
  let U := fun v : EntryIndex k N × Bool=>physicalEntryDirection P.K v.1 v.2
  let τ := physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹
  exact (∫ ω,(quadraticDefect (d+1) (P.constant ζ) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ (G ω))+
      τ (W.actualCovarianceError P N (G ω)*G ω))*F ω ∂μ)+
    (∑ v,W.entryCoordinateVariance N v*∫ ω,τ (U v*G ω)*
      singleTraceProductDerivative P p hP l v (W.entryTuple N ω) ∂μ)

theorem actual_scalar_loop_mean_rate [IsProbabilityMeasure μ]
    {d : ℕ} {ι : Type*} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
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
    ∀ᶠ N in atTop,‖W.actualScalarLoopMean P p hP N (ζ N) (l.map (S N))‖≤(N:ℝ)^(-c) := by
  let c₀ := ((1/2:ℝ)+c)/2
  have hc₀ : c₀<1/2 := by dsimp [c₀]; linarith
  have hgap : 0<c₀-c := by dsimp [c₀]; linarith
  have hH := W.singleHigherCumulantTuple_expectation_rate P p hP ζ hζ S l 8 K B
    hK hBnonneg hKentries hB hshift M hM hMsd hζG hG C r hC hζrough hrough c₀ hc₀
  have hR := W.actual_scalar_cumulant_remainder_negligible P p hP ζ hζ S l 1 C K B r
    hC hK hBnonneg hKentries hB hshift hζrough hrough M hM hMm hMsd hζG hG
  filter_upwards [hH,hR,eventually_constant_le_nat_rpow 2 (c₀-c) hgap,eventually_ge_atTop 1]
    with N hHN hRN htwo hN
  have hNpos : 0<N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast hNpos
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hζR := normPolynomialBound_of_entry_bound _ C r hC (hζrough N hNpos)
  have hSR : ∀ T∈l.map (S N),NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate T.z (hermitianMatricesFromEntries z))⁻¹) := by
    intro T hT
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hT
    exact normPolynomialBound_of_entry_bound _ C r hC (fun z a b=>hrough N hNpos z i a b)
  have hid : W.actualScalarLoopMean P p hP N (ζ N) (l.map (S N))=
      -((∫ ω,W.singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) 8 (W.entryTuple N ω) ∂μ)+
        W.actualScalarCumulantResidual P p hP N (ζ N) (hζ N) (l.map (S N)) 8) := by
    rw [W.integral_singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) 8 hζR hSR]
    unfold actualScalarLoopMean actualScalarCumulantResidual
    dsimp only
    ring
  rw [hid,norm_neg]
  apply (norm_add_le _ _).trans
  have hr : ‖W.actualScalarCumulantResidual P p hP N (ζ N) (hζ N) (l.map (S N)) 8‖≤(N:ℝ)^(-c₀) := by
    apply hRN.trans
    simp only [pow_one]
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc
    _ ≤ (N:ℝ)^(-c₀)+(N:ℝ)^(-c₀) := add_le_add hHN.2 hr
    _ = 2*(N:ℝ)^(-c₀) := by ring
    _ ≤ (N:ℝ)^(c₀-c)*(N:ℝ)^(-c₀) := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [←Real.rpow_add hn]; congr 1; ring

end WignerInput
end PolynomialWigner
