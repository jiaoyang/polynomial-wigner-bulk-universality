import PolynomialWigner.NormalizedSchurContractions
import PolynomialWigner.NormalizedOverlapRandomLift
import PolynomialWigner.StochasticBackgroundConstants

/-! Proposition 4.7 for an exact Schur spectral representation. The only
probabilistic inputs are the overlap maximum, the scalar reciprocal sum,
and bounded lift/background matrices on overwhelming events. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
namespace Pencil
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k d : ℕ}
variable (P : Pencil k d)
    (D : (N : ℕ) → Ω → Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : (N : ℕ) → Ω → Matrix (Fin (d+1)×Fin N) (Fin N) ℂ)
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (ρ : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (a₀ : Fin (d+1))
    (b : Fin k → ℝ) (a v : ℕ → Ω → ℝ) (E σ R m : ℝ)
    (ha : ∀N ω,0≤a N ω) (hb : ∀r,0≤b r) (hv : ∀N ω,0≤v N ω)
    (haSD : StochasticallyDominated μ a (fun _=>1))
    (hvSD : StochasticallyDominated μ v (fun _=>1)) (hσ : 0<σ) (hR : 0≤R) (hm : 0<m)
    (hK : ∀r,L2ActionBound (P.K r) (b r))
    (hρ : ρ a₀ a₀=(σ:ℂ))
    (w z : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (hz : ∀ᶠ N in atTop,‖z N‖≤R ∧ m≤|(z N).im|)
    (hδ : StochasticallyDominated μ
      (fun N ω=>(mesoscopicOverlapMaximum (fun i=>x N ω i-E)
        ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) ρ a₀ : ℝ)) (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hwrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (z N))) (fun _=>1))
    (G : ℕ → Set Ω)
    (hG : ∀s : ℝ,0<s → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-s)))
    (hD : ∀ᶠ N in atTop,∀ω∈G N,L2ActionBound (D N ω) (a N ω))
    (hV : ∀ᶠ N in atTop,∀ω∈G N,L2ActionBound (V N ω) (v N ω))

include ha hb hv haSD hvSD hσ hR hm hK hρ hw hδ hwrecip hG hD hV in
 theorem spectralSchur_transpose_stochasticallyDominated_random_bounds
    (hKreal : ∀r,(P.K r).transpose=P.K r)
    (hVreal : ∀ᶠ N in atTop,∀ω∈G N,∀a i,star (V N ω a i)=V N ω a i) :
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction (P.spectralSchurBlocks (D N ω) (V N ω) (x N ω) E σ (w N))-
        Matrix.trace (varianceMap P.K ρ*ρ)*resolventDerivative (rescaledParticles (x N ω) E σ) (w N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let F := fun N ω=>weightedSpectralKernel (overlapContractionCoefficient P.K (V N ω) false)
    (normalizedSpectralWeight (x N ω) E σ (w N) 1) (normalizedSpectralWeight (x N ω) E σ (w N) 1)
  have hf := normalizedSpectralWeight_sum_stochasticallyDominated x E σ m hσ hm w
    (hw.mono fun _ h=>h.2) hwrecip 0
  have hback := (((stochasticallyDominated_nat_rpow (μ:=μ) (-1:ℝ)).mul_unit_rpow
    ((stochasticallyDominated_const (μ:=μ) 1).add_one_scale hf)).mul_unit_rpow
      (P.transposeBackgroundConstant_stochasticallyDominated b haSD hvSD)).rpow_scale_mono
      (b:= -(1:ℝ)/6) (by norm_num)
  have hcenter := normalizedOverlapContraction_stochasticallyDominated_random_lift P.K ρ a₀ x V b v E σ R m
    hb hv hvSD hσ hR hm hK false 1 (Or.inl rfl) w w hw hw hδ hwrecip hwrecip G hG hV
  have htotal := hback.add_same_scale hcenter
  apply htotal.mono_on_good_event G hG _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hD,hV,hVreal] with N hN hDN hVN hRN
  intro ω hω
  have hn : N≠0 := by omega
  have hbnd := P.scalarTransposeContraction_normalized_error hn (D N ω) (V N ω) (x N ω) E σ (w N)
    hKreal (hRN ω hω) (a N ω) (v N ω) b (ha N ω) (hv N ω) hb (hDN ω hω) hK (hVN ω hω)
  have hmain := normalized_transpose_main (x N ω) E σ hn (ne_of_gt hσ)
    (Matrix.trace (varianceMap P.K ρ*ρ)) (w N)
  rw [abs_of_nonneg (norm_nonneg _)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F N ω) _).trans
  apply le_abs_self _ |>.trans' ?_
  rw [←hmain,hρ]
  dsimp only [F] at *
  apply add_le_add_right
  exact hbnd.trans_eq (by simp only [Real.rpow_neg_one]; ring)

include ha hb hv haSD hvSD hσ hR hm hK hρ hw hz hδ hwrecip hzrecip hG hD hV in
 theorem spectralSchur_interaction_stochasticallyDominated_random_bounds (β : Beta)
    (hDJ : ∀ᶠ N in atTop,∀ω∈G N,D N ω*fullPhysicalLift (distinguished d)=0)
    (hJD : ∀ᶠ N in atTop,∀ω∈G N,fullPhysicalLift (distinguished d)*D N ω=0)
    (hGram : ∀ᶠ N in atTop,∀ω∈G N,(V N ω).conjTranspose*fullPhysicalLift (distinguished d)*V N ω=
      (1 : Matrix (Fin N) (Fin N) ℂ)) :
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ) (P.spectralSchurBlocks (D N ω) (V N ω) (x N ω) E σ (w N))
          (P.spectralSchurBlocks (D N ω) (V N ω) (x N ω) E σ (z N))-
        (2/β.value)*Matrix.trace (varianceMap P.K ρ*ρ)*interaction (rescaledParticles (x N ω) E σ) (w N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let c := (2:ℂ)/(β.value*(σ:ℂ))
  let F := fun N ω=>weightedSpectralKernel (overlapContractionCoefficient P.K (V N ω) true)
    (normalizedSpectralWeight (x N ω) E σ (w N) 1) (normalizedSpectralWeight (x N ω) E σ (z N) 2)
  have hf := normalizedSpectralWeight_sum_stochasticallyDominated x E σ m hσ hm z
    (hz.mono fun _ h=>h.2) hzrecip 1
  have hback := (((stochasticallyDominated_nat_rpow (μ:=μ) (-1:ℝ)).mul_unit_rpow hf).mul_unit_rpow
    (P.interactionBackgroundConstant_stochasticallyDominated β σ b haSD hvSD)).rpow_scale_mono
      (b:= -(1:ℝ)/6) (by norm_num)
  have hcenter := (normalizedOverlapContraction_stochasticallyDominated_random_lift P.K ρ a₀ x V b v E σ R m
    hb hv hvSD hσ hR hm hK true 2 (Or.inr rfl) w z hw hz hδ hwrecip hzrecip G hG hV).const_mul ‖c‖
  have htotal := hback.add_same_scale hcenter
  apply htotal.mono_on_good_event G hG _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1,hD,hV,hDJ,hJD,hGram] with N hN hDN hVN hDJN hJDN hGramN
  intro ω hω
  have hn : N≠0 := by omega
  have hbnd := P.scalarInteraction_normalized_error hn β (D N ω) (V N ω) (x N ω) E σ (w N) (z N)
    (hDJN ω hω) (hJDN ω hω) (hGramN ω hω) (a N ω) (v N ω) b (ha N ω) (hv N ω) hb (hDN ω hω) hK (hVN ω hω)
  have hmain := normalized_interaction_main β (x N ω) E σ hn (ne_of_gt hσ)
    (Matrix.trace (varianceMap P.K ρ*ρ)) (w N) (z N)
  rw [abs_of_nonneg (norm_nonneg _)]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (c*F N ω) _).trans
  apply le_abs_self _ |>.trans' ?_
  rw [←hmain,hρ]
  dsimp only [F,c] at *
  rw [←mul_sub,norm_mul]
  apply add_le_add_right
  exact hbnd.trans_eq (by simp only [Real.rpow_neg_one]; ring)

end Pencil
end PolynomialWigner
