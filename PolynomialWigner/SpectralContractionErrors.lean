import PolynomialWigner.TransposeBackgroundBounds

/-! Quantitative deterministic versions of both error terms in Lemma 4.6. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

 theorem scalarTransposeContraction_spectral_error
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hKreal : ∀r,(P.K r).transpose=P.K r) (hVreal : ∀a l,star (V a l)=V a l)
    (a v : ℝ) (b : Fin k → ℝ) (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (P.K r) (b r)) (hV : L2ActionBound V v) :
    ‖P.scalarTransposeContraction (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))-
      (N:ℂ)⁻¹^2*(∑i,∑j,(f i*f j)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j))‖≤
      (N:ℝ)⁻¹^2*
        ((((d+1:ℕ):ℝ)*partialTransposeBound (Fin (d+1)) a*a*∑r,b r^2)*(N:ℝ)+
         (2*partialTransposeBound (Fin (d+1)) a*v^2*∑r,b r^2)*(∑i,‖f i‖)) := by
  rw [P.scalarTransposeContraction_spectral D V f hKreal hVreal,add_sub_cancel_left,norm_mul]
  simp only [norm_pow,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Fintype.card_fin] using transpose_background_sum_bound P.K D V f a v b ha hv hb hD hK hV)
    (sq_nonneg _)

 theorem scalarInteraction_spectral_error (β : Beta) (σ : ℂ)
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ) (f g : Fin N → ℂ)
    (hDJ : D*fullPhysicalLift (distinguished d)=0)
    (hJD : fullPhysicalLift (distinguished d)*D=0)
    (hGram : V.conjTranspose*fullPhysicalLift (distinguished d)*V=(1 : Matrix (Fin N) (Fin N) ℂ))
    (a v : ℝ) (b : Fin k → ℝ) (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (P.K r) (b r)) (hV : L2ActionBound V v) :
    ‖P.scalarInteraction β σ (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))
      (physicalBlocks (D+V*Matrix.diagonal g*V.conjTranspose))-
      (2/(β.value*(N:ℂ)^3*σ))*(∑i,∑j,(f i*g j^2)*
        Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V j i))‖≤
      ‖(2:ℂ)/(β.value*(N:ℂ)^3*σ)‖*
        ((∑r,internalTraceBound (P.K r) a*b r*v^2)*(∑i,‖g i‖^2)) := by
  rw [P.scalarInteraction_spectral β σ D V f g hDJ hJD hGram,add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (interaction_background_sum_bound P.K D V g a v b ha hv hb hD hK hV) (norm_nonneg _)

end Pencil
end PolynomialWigner
