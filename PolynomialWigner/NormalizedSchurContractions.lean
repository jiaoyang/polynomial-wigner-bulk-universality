import PolynomialWigner.NormalizedContractionIdentities
import PolynomialWigner.SpectralContractionErrors

/-! Dimension-independent background bounds after microscopic normalization. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1000000
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

 def spectralSchurBlocks (_P : Pencil k d)
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ)
    (x : Fin N → ℝ) (E σ : ℝ) (w : ℂ) :=
    physicalBlocks (D+V*Matrix.diagonal (fun i=>((x i:ℂ)-spectralParameter N E σ w)⁻¹)*V.conjTranspose)

 def transposeBackgroundConstant (_P : Pencil k d) (a v : ℝ) (b : Fin k → ℝ) : ℝ :=
    ((d+1:ℕ):ℝ)*partialTransposeBound (Fin (d+1)) a*a*(∑r,b r^2)+
    2*partialTransposeBound (Fin (d+1)) a*v^2*(∑r,b r^2)

 def interactionBackgroundConstant (β : Beta) (σ a v : ℝ) (b : Fin k → ℝ) : ℝ :=
    ‖(2:ℂ)/(β.value*(σ:ℂ))‖*(∑r,internalTraceBound (P.K r) a*b r*v^2)

 theorem scalarTransposeContraction_normalized_error (hN : N≠0)
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ)
    (x : Fin N → ℝ) (E σ : ℝ) (w : ℂ)
    (hKreal : ∀r,(P.K r).transpose=P.K r) (hVreal : ∀a l,star (V a l)=V a l)
    (a v : ℝ) (b : Fin k → ℝ) (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (P.K r) (b r)) (hV : L2ActionBound V v) :
    ‖P.scalarTransposeContraction (P.spectralSchurBlocks D V x E σ w)-
      weightedSpectralKernel (overlapContractionCoefficient P.K V false)
        (normalizedSpectralWeight x E σ w 1) (normalizedSpectralWeight x E σ w 1)‖≤
      (N:ℝ)⁻¹*P.transposeBackgroundConstant a v b*(1+∑i,‖normalizedSpectralWeight x E σ w 1 i‖) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN
  rw [normalized_weightedSpectralKernel]
  simp only [overlapContractionCoefficient,Bool.false_eq_true,↓reduceIte,pow_one]
  have hh := P.scalarTransposeContraction_spectral_error D V
    (fun i=>((x i:ℂ)-spectralParameter N E σ w)⁻¹) hKreal hVreal a v b ha hv hb hD hK hV
  apply hh.trans
  rw [normalized_spectral_abs_sum]
  dsimp [transposeBackgroundConstant]
  simp only [pow_one]
  have hsum : 0≤∑i,‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖ := Finset.sum_nonneg fun _ _=>norm_nonneg _
  have hg : 0≤partialTransposeBound (Fin (d+1)) a := by unfold partialTransposeBound; positivity
  have hb2 : 0≤∑r,b r^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hn0 : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let A := ((d+1:ℕ):ℝ)*partialTransposeBound (Fin (d+1)) a*a*(∑r,b r^2)
  let B := 2*partialTransposeBound (Fin (d+1)) a*v^2*(∑r,b r^2)
  let S := ∑i,‖((x i:ℂ)-spectralParameter N E σ w)⁻¹‖
  change (N:ℝ)⁻¹^2*(A*(N:ℝ)+B*S)≤(N:ℝ)⁻¹*(A+B)*(1+(N:ℝ)⁻¹*S)
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hS : 0≤S := hsum
  have hni : 0≤(N:ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  have he : (N:ℝ)⁻¹^2*(A*(N:ℝ)+B*S)=(N:ℝ)⁻¹*A+(N:ℝ)⁻¹^2*B*S := by
    field_simp [hn]
    <;> ring
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (N:ℝ)⁻¹) hA) hS,mul_nonneg hni hB]

 theorem scalarInteraction_normalized_error (hN : N≠0) (β : Beta)
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ)
    (x : Fin N → ℝ) (E σ : ℝ) (w z : ℂ)
    (hDJ : D*fullPhysicalLift (distinguished d)=0)
    (hJD : fullPhysicalLift (distinguished d)*D=0)
    (hGram : V.conjTranspose*fullPhysicalLift (distinguished d)*V=(1 : Matrix (Fin N) (Fin N) ℂ))
    (a v : ℝ) (b : Fin k → ℝ) (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (P.K r) (b r)) (hV : L2ActionBound V v) :
    ‖P.scalarInteraction β (σ:ℂ) (P.spectralSchurBlocks D V x E σ w) (P.spectralSchurBlocks D V x E σ z)-
      (2/(β.value*(σ:ℂ)))*weightedSpectralKernel (overlapContractionCoefficient P.K V true)
        (normalizedSpectralWeight x E σ w 1) (normalizedSpectralWeight x E σ z 2)‖≤
      P.interactionBackgroundConstant β σ a v b*(N:ℝ)⁻¹*(∑i,‖normalizedSpectralWeight x E σ z 2 i‖) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN
  rw [normalized_weightedSpectralKernel]
  simp only [overlapContractionCoefficient,↓reduceIte]
  have he : (2/(β.value*(σ:ℂ)))*((N:ℂ)⁻¹^(2+1))=2/(β.value*(N:ℂ)^3*(σ:ℂ)) :=
    (interaction_normalization_factor β σ).symm
  rw [←mul_assoc,he]
  have hh := P.scalarInteraction_spectral_error β (σ:ℂ) D V
    (fun i=>((x i:ℂ)-spectralParameter N E σ w)⁻¹)
    (fun i=>((x i:ℂ)-spectralParameter N E σ z)⁻¹) hDJ hJD hGram a v b ha hv hb hD hK hV
  apply hh.trans_eq
  rw [norm_interaction_normalization_factor,normalized_spectral_abs_sum]
  dsimp [interactionBackgroundConstant]
  ring

end Pencil
end PolynomialWigner
