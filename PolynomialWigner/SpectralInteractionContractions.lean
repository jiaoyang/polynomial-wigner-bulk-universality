import PolynomialWigner.SpectralProjectorContractions
import PolynomialWigner.ScalarContractions

/-! The exact complex covariance channel of the scalar interaction. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000
variable {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ}

/-- The internal contraction as an actual linear map on full matrices. -/
def fullInternalTrace (K : Matrix m m ℂ) :
    Matrix (m × Fin N) (m × Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun A := physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks A)
  map_add' A B := by
    ext i j
    simp [physicalTraceMatrix,Matrix.mul_add,physicalBlocks_apply,Matrix.add_apply]
  map_smul' c A := by
    ext i j
    simp [physicalTraceMatrix,Matrix.mul_smul,physicalBlocks_apply,Matrix.smul_apply]

@[simp] theorem fullInternalTrace_apply (K : Matrix m m ℂ)
    (A : Matrix (m × Fin N) (m × Fin N) ℂ) :
    fullInternalTrace K A=physicalTraceMatrix (Matrix.traceLinearMap m ℂ ℂ) K (physicalBlocks A) := rfl

/-- Summing (4.39) gives the exact double spectral contraction. -/
theorem internalTrace_spectral_product (K : Matrix m m ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (f g : Fin N → ℂ) :
    Matrix.trace (fullInternalTrace K (V*Matrix.diagonal f*V.conjTranspose)*
      fullInternalTrace K (V*Matrix.diagonal g*V.conjTranspose)) =
      ∑ i,∑ j,(f i*g j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V j i) := by
  rw [spectral_sandwich_eq_projectors,spectral_sandwich_eq_projectors]
  simp only [map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  simp only [fullInternalTrace_apply,physicalTraceMatrix_projector_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

 theorem internalTrace_background_spectral_product (K : Matrix m m ℂ)
    (D : Matrix (m × Fin N) (m × Fin N) ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (f g : Fin N → ℂ) :
    Matrix.trace (fullInternalTrace K (D+V*Matrix.diagonal f*V.conjTranspose)*
      fullInternalTrace K (V*Matrix.diagonal g*V.conjTranspose)) =
      (∑ i,∑ j,(f i*g j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V j i))+
      (∑ j,g j*Matrix.trace (fullInternalTrace K D*fullInternalTrace K (liftedColumnProjector V j))) := by
  rw [map_add,Matrix.add_mul,Matrix.trace_add,internalTrace_spectral_product]
  rw [spectral_sandwich_eq_projectors]
  simp only [map_sum,map_smul,Finset.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  exact add_comm _ _

 theorem variance_spectral_contraction {k : ℕ} (K : Fin k → Matrix m m ℂ)
    (D : Matrix (m × Fin N) (m × Fin N) ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (f g : Fin N → ℂ) :
    (∑ r,Matrix.trace (fullInternalTrace (K r) (D+V*Matrix.diagonal f*V.conjTranspose)*
      fullInternalTrace (K r) (V*Matrix.diagonal g*V.conjTranspose))) =
      (∑ i,∑ j,(f i*g j)*Matrix.trace (varianceMap K (physicalOverlap V i j)*physicalOverlap V j i))+
      ∑ r,∑ j,g j*Matrix.trace (fullInternalTrace (K r) D*fullInternalTrace (K r) (liftedColumnProjector V j)) := by
  simp only [internalTrace_background_spectral_product,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←Finset.mul_sum]
  congr 1
  simp only [varianceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Matrix.trace_sum]

/-- Formula (4.37), with the algebraic normalization and absence of a
background term stated on actual matrices. -/
theorem schur_projected_square (D J : Matrix (m × Fin N) (m × Fin N) ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hDJ : D*J=0) (hJD : J*D=0) (hV : V.conjTranspose*J*V=1) :
    (D+V*Matrix.diagonal f*V.conjTranspose)*J*(D+V*Matrix.diagonal f*V.conjTranspose)=
      V*Matrix.diagonal (fun i=>f i^2)*V.conjTranspose := by
  simp only [Matrix.add_mul,Matrix.mul_add,hDJ,Matrix.zero_mul,zero_add]
  have hzero : V*Matrix.diagonal f*V.conjTranspose*J*D=0 := by
    simp only [Matrix.mul_assoc,hJD,Matrix.mul_zero]
  rw [hzero,zero_add]
  calc
    _ = V*Matrix.diagonal f*(V.conjTranspose*J*V)*Matrix.diagonal f*V.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hV,Matrix.mul_one]
      have hd : Matrix.diagonal f*Matrix.diagonal f=Matrix.diagonal (fun i=>f i^2) := by
        simp only [Matrix.diagonal_mul_diagonal,Pi.mul_apply,pow_two]
      rw [←hd]
      simp only [Matrix.mul_assoc]

namespace Pencil
variable {k d : ℕ} (P : Pencil k d)

/-- The interaction of (4.24) equals its actual overlap double sum plus the
explicit background error. This identity holds before any estimates. -/
theorem scalarInteraction_spectral (β : Beta) (σ : ℂ)
    (D : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (V : Matrix (Fin (d+1) × Fin N) (Fin N) ℂ) (f g : Fin N → ℂ)
    (hDJ : D*fullPhysicalLift (distinguished d)=0)
    (hJD : fullPhysicalLift (distinguished d)*D=0)
    (hV : V.conjTranspose*fullPhysicalLift (distinguished d)*V=(1 : Matrix (Fin N) (Fin N) ℂ)) :
    P.scalarInteraction β σ (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))
      (physicalBlocks (D+V*Matrix.diagonal g*V.conjTranspose)) =
    (2/(β.value*(N:ℂ)^3*σ))*
      (∑ i,∑ j,(f i*g j^2)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V j i))+
    (2/(β.value*(N:ℂ)^3*σ))*
      (∑ r,∑ j,g j^2*Matrix.trace (fullInternalTrace (P.K r) D*
        fullInternalTrace (P.K r) (liftedColumnProjector V j))) := by
  have hsq := schur_projected_square D (fullPhysicalLift (distinguished d)) V g hDJ hJD hV
  have hm : physicalBlocks (D+V*Matrix.diagonal g*V.conjTranspose)*physicalLift (n:=Fin N) (distinguished d)*
      physicalBlocks (D+V*Matrix.diagonal g*V.conjTranspose) =
      physicalBlocks (V*Matrix.diagonal (fun i=>g i^2)*V.conjTranspose) := by
    rw [←hsq]
    simp only [map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply]
  unfold scalarInteraction
  rw [hm]
  change _*(∑ r,Matrix.trace (fullInternalTrace (P.K r) (D+V*Matrix.diagonal f*V.conjTranspose)*
    fullInternalTrace (P.K r) (V*Matrix.diagonal (fun i=>g i^2)*V.conjTranspose)))=_
  rw [variance_spectral_contraction,mul_add]

end Pencil
end PolynomialWigner
