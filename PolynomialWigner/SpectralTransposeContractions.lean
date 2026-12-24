import PolynomialWigner.SpectralInteractionContractions
import PolynomialWigner.PhysicalPartialTransposeL2

/-! The real transpose channel in Lemma 4.6, with the physical transpose
and the nonconjugated overlap coefficient kept explicit. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1800000
variable {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ}

@[simp] theorem physicalBlocks_partialTranspose (A : Matrix (m × Fin N) (m × Fin N) ℂ) :
    physicalBlocks (physicalPartialTranspose A)=(physicalBlocks A).transpose := rfl

/-- Equation (4.40), obtained by expanding only internal and physical indices. -/
theorem physical_projector_transpose_contraction (K : Matrix m m ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (i j : Fin N)
    (hK : K.transpose=K) (hV : ∀ a l,star (V a l)=V a l) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (liftedColumnProjector V i)*
      fullPhysicalLift K*liftedColumnProjector V j)=
      Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    fullPhysicalLift_apply,physicalPartialTranspose_apply,liftedColumnProjector,Matrix.of_apply,
    hV,physicalOverlap_apply,Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  conv_lhs =>
    arg 2; ext a
    arg 2; ext p
    arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    arg 2; ext p
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    arg 2; ext d
    arg 2; ext p
    arg 2; ext b
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro q hq
  have hsym : K d b=K b d := congrArg (fun M=>M b d) hK
  rw [hsym]
  ring

@[simp] theorem physicalPartialTranspose_add
    (A B : Matrix (m×Fin N) (m×Fin N) ℂ) :
    physicalPartialTranspose (A+B)=physicalPartialTranspose A+physicalPartialTranspose B := rfl

@[simp] theorem physicalPartialTranspose_smul (c : ℂ)
    (A : Matrix (m×Fin N) (m×Fin N) ℂ) :
    physicalPartialTranspose (c • A)=c • physicalPartialTranspose A := rfl

@[simp] theorem physicalPartialTranspose_sum {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (m×Fin N) (m×Fin N) ℂ) :
    physicalPartialTranspose (∑i∈s,A i)=∑i∈s,physicalPartialTranspose (A i) := by
  ext p q
  simp only [physicalPartialTranspose,Matrix.of_apply,Matrix.sum_apply]

/-- The pure spectral term in the real channel. -/
theorem transpose_spectral_product (K : Matrix m m ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (f g : Fin N → ℂ)
    (hK : K.transpose=K) (hV : ∀a l,star (V a l)=V a l) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (V*Matrix.diagonal f*V.conjTranspose)*
      fullPhysicalLift K*(V*Matrix.diagonal g*V.conjTranspose))=
      ∑i,∑j,(f i*g j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j) := by
  rw [spectral_sandwich_eq_projectors,spectral_sandwich_eq_projectors]
  simp only [physicalPartialTranspose_sum,physicalPartialTranspose_smul,Finset.mul_sum,
    Finset.sum_mul,Matrix.trace_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.trace_smul,smul_eq_mul,physical_projector_transpose_contraction K V _ _ hK hV]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The real scalar channel before estimating its three background terms. -/
theorem transpose_background_spectral_product (K : Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hK : K.transpose=K) (hV : ∀a l,star (V a l)=V a l) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (D+V*Matrix.diagonal f*V.conjTranspose)*
      fullPhysicalLift K*(D+V*Matrix.diagonal f*V.conjTranspose))=
      (∑i,∑j,(f i*f j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j))+
      Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*D)+
      ∑i,f i*(Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*
        liftedColumnProjector V i)+Matrix.trace (fullPhysicalLift K*
        physicalPartialTranspose (liftedColumnProjector V i)*fullPhysicalLift K*D)) := by
  simp only [physicalPartialTranspose_add,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,
    transpose_spectral_product K V f f hK hV]
  rw [spectral_sandwich_eq_projectors]
  simp only [physicalPartialTranspose_sum,physicalPartialTranspose_smul,Finset.mul_sum,
    Finset.sum_mul,Matrix.trace_sum,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,mul_add,Finset.sum_add_distrib]
  abel

namespace Pencil
variable {k d : ℕ} (P : Pencil k d)

 theorem scalarTransposeContraction_eq_full
    (A : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ) :
    P.scalarTransposeContraction (physicalBlocks A)=(N:ℂ)⁻¹^2*∑r,
      Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose A*fullPhysicalLift (P.K r)*A) := by
  unfold scalarTransposeContraction
  have he (r : Fin k) :
      physicalScalarTrace (N:ℂ)⁻¹
        (physicalLift (P.K r)*(physicalBlocks A).transpose*physicalLift (P.K r)*physicalBlocks A)=
        (N:ℂ)⁻¹*Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose A*fullPhysicalLift (P.K r)*A) := by
    have hm : physicalLift (P.K r)*(physicalBlocks A).transpose*physicalLift (P.K r)*physicalBlocks A=
        physicalBlocks (fullPhysicalLift (P.K r)*physicalPartialTranspose A*fullPhysicalLift (P.K r)*A) := by
      simp only [map_mul,physicalBlocks_partialTranspose,fullPhysicalLift,AlgEquiv.apply_symm_apply]
    rw [hm,physicalScalarTrace_apply,trace_physicalBlockMean]
  simp only [he,←Finset.mul_sum]
  ring

/-- Exact normalized real expansion, retaining each explicit background term. -/
 theorem scalarTransposeContraction_spectral
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hK : ∀r,(P.K r).transpose=P.K r) (hV : ∀a l,star (V a l)=V a l) :
    P.scalarTransposeContraction (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))=
      (N:ℂ)⁻¹^2*(∑i,∑j,(f i*f j)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j))+
      (N:ℂ)⁻¹^2*(∑r,(Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose D*fullPhysicalLift (P.K r)*D)+
        ∑i,f i*(Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose D*fullPhysicalLift (P.K r)*
          liftedColumnProjector V i)+Matrix.trace (fullPhysicalLift (P.K r)*
          physicalPartialTranspose (liftedColumnProjector V i)*fullPhysicalLift (P.K r)*D)))) := by
  rw [P.scalarTransposeContraction_eq_full]
  simp only [transpose_background_spectral_product _ _ _ _ (hK _) hV,Finset.sum_add_distrib]
  have he : (∑r,∑i,∑j,(f i*f j)*Matrix.trace (P.K r*physicalOverlap V i j*P.K r*physicalOverlap V i j))=
      ∑i,∑j,(f i*f j)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.mul_sum]
    congr 1
    simp only [varianceMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Matrix.trace_sum]
  rw [he]
  ring

end Pencil
end PolynomialWigner
