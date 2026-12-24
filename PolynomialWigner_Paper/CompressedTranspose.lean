import PolynomialWigner_Paper.RealCoupling

/-! Spectral expansion with a real compressed perturbation. Adapted from
SpectralTransposeContractions and SpectralContractionErrors. -/
noncomputable section
namespace PolynomialWigner.Paper45
set_option maxHeartbeats 2000000
variable {d k N : ℕ}
local notation "m" => Fin (d+1)

theorem compressedProjector (K : Matrix m m ℂ)
    (V : Matrix (m × Fin N) (Fin N) ℂ) (i j : Fin N)
    (hK : K.conjTranspose=K) (hV : RealCoupling K V) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (liftedColumnProjector V i)*
      fullPhysicalLift K*liftedColumnProjector V j)=
      Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    fullPhysicalLift_apply,physicalPartialTranspose_apply,liftedColumnProjector,Matrix.of_apply,
    physicalOverlap_apply,Finset.sum_mul,Finset.mul_sum,ite_mul,mul_ite,zero_mul,mul_zero,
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
  conv_lhs => rw [shuffle5]
  conv_rhs => rw [shuffle5]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  let c := K a y * V (y,x) i * star (V (a,p) j)
  calc
    _ = c * coupling K V p x i j := by
      simp only [coupling,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      unfold c
      ring
    _ = c * star (coupling K V p x i j) := by rw [hV]
    _ = _ := by
      have hsym (u v : m) : star (K u v)=K v u := congrArg (fun M => M v u) hK
      simp only [coupling,star_sum,star_mul,star_star,hsym,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      unfold c
      ring

/-- The pure spectral term in the real channel. -/
theorem compressedSpectral (K : Matrix m m ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (f g : Fin N → ℂ)
    (hK : K.conjTranspose=K) (hV : RealCoupling K V) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (V*Matrix.diagonal f*V.conjTranspose)*
      fullPhysicalLift K*(V*Matrix.diagonal g*V.conjTranspose))=
      ∑i,∑j,(f i*g j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j) := by
  rw [spectral_sandwich_eq_projectors,spectral_sandwich_eq_projectors]
  simp only [physicalPartialTranspose_sum,physicalPartialTranspose_smul,Finset.mul_sum,
    Finset.sum_mul,Matrix.trace_sum,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    Matrix.trace_smul,smul_eq_mul,compressedProjector K V _ _ hK hV]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The real scalar channel before estimating its three background terms. -/
theorem compressedBackground (K : Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hK : K.conjTranspose=K) (hV : RealCoupling K V) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose (D+V*Matrix.diagonal f*V.conjTranspose)*
      fullPhysicalLift K*(D+V*Matrix.diagonal f*V.conjTranspose))=
      (∑i,∑j,(f i*f j)*Matrix.trace (K*physicalOverlap V i j*K*physicalOverlap V i j))+
      Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*D)+
      ∑i,f i*(Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*
        liftedColumnProjector V i)+Matrix.trace (fullPhysicalLift K*
        physicalPartialTranspose (liftedColumnProjector V i)*fullPhysicalLift K*D)) := by
  simp only [physicalPartialTranspose_add,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,
    compressedSpectral K V f f hK hV]
  rw [spectral_sandwich_eq_projectors]
  simp only [physicalPartialTranspose_sum,physicalPartialTranspose_smul,Finset.mul_sum,
    Finset.sum_mul,Matrix.trace_sum,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,mul_add,Finset.sum_add_distrib]
  abel

variable (P : Pencil k d)
 theorem compressedTranspose
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hV : ∀ r, RealCoupling (P.K r) V) :
    P.scalarTransposeContraction (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))=
      (N:ℂ)⁻¹^2*(∑i,∑j,(f i*f j)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j))+
      (N:ℂ)⁻¹^2*(∑r,(Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose D*fullPhysicalLift (P.K r)*D)+
        ∑i,f i*(Matrix.trace (fullPhysicalLift (P.K r)*physicalPartialTranspose D*fullPhysicalLift (P.K r)*
          liftedColumnProjector V i)+Matrix.trace (fullPhysicalLift (P.K r)*
          physicalPartialTranspose (liftedColumnProjector V i)*fullPhysicalLift (P.K r)*D)))) := by
  rw [P.scalarTransposeContraction_eq_full]
  simp only [compressedBackground _ _ _ _ (P.hermitian _) (hV _),Finset.sum_add_distrib]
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

 theorem compressedTransposeError
    (D : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ)
    (V : Matrix (Fin (d+1)×Fin N) (Fin N) ℂ) (f : Fin N → ℂ)
    (hVreal : ∀ r, RealCoupling (P.K r) V)
    (a v : ℝ) (b : Fin k → ℝ) (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (P.K r) (b r)) (hV : L2ActionBound V v) :
    ‖P.scalarTransposeContraction (physicalBlocks (D+V*Matrix.diagonal f*V.conjTranspose))-
      (N:ℂ)⁻¹^2*(∑i,∑j,(f i*f j)*Matrix.trace (varianceMap P.K (physicalOverlap V i j)*physicalOverlap V i j))‖≤
      (N:ℝ)⁻¹^2*
        ((((d+1:ℕ):ℝ)*partialTransposeBound (Fin (d+1)) a*a*∑r,b r^2)*(N:ℝ)+
         (2*partialTransposeBound (Fin (d+1)) a*v^2*∑r,b r^2)*(∑i,‖f i‖)) := by
  rw [compressedTranspose P D V f hVreal,add_sub_cancel_left,norm_mul]
  simp only [norm_pow,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [Fintype.card_fin] using transpose_background_sum_bound P.K D V f a v b ha hv hb hD hK hV)
    (sq_nonneg _)

#print axioms compressedTransposeError
end PolynomialWigner.Paper45
