import PolynomialWigner.SpectralBackgroundBounds
import PolynomialWigner.SpectralTransposeContractions

/-! The background bound in the real contraction (4.35). -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000
variable {m : Type*} [Fintype m] [DecidableEq m] {N : ℕ}

 theorem trace_partialTranspose_pair
    (A B : Matrix (m×Fin N) (m×Fin N) ℂ) :
    Matrix.trace (physicalPartialTranspose A*B)=Matrix.trace (A*physicalPartialTranspose B) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    physicalPartialTranspose_apply]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]

 theorem partialTranspose_fullLift_left (K : Matrix m m ℂ)
    (A : Matrix (m×Fin N) (m×Fin N) ℂ) :
    physicalPartialTranspose (fullPhysicalLift K*A)=fullPhysicalLift K*physicalPartialTranspose A := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [physicalPartialTranspose_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    fullPhysicalLift_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

 theorem partialTranspose_fullLift_right (K : Matrix m m ℂ)
    (A : Matrix (m×Fin N) (m×Fin N) ℂ) :
    physicalPartialTranspose (A*fullPhysicalLift K)=physicalPartialTranspose A*fullPhysicalLift K := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [physicalPartialTranspose_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    fullPhysicalLift_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

 theorem trace_transpose_contraction_symm (K : Matrix m m ℂ)
    (A B : Matrix (m×Fin N) (m×Fin N) ℂ) :
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose A*fullPhysicalLift K*B)=
    Matrix.trace (fullPhysicalLift K*physicalPartialTranspose B*fullPhysicalLift K*A) := by
  calc
    _ = Matrix.trace (physicalPartialTranspose A*(fullPhysicalLift K*B*fullPhysicalLift K)) := by
      calc
        _ = Matrix.trace (fullPhysicalLift K*(physicalPartialTranspose A*fullPhysicalLift K*B)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((physicalPartialTranspose A*fullPhysicalLift K*B)*fullPhysicalLift K) := Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (A*physicalPartialTranspose (fullPhysicalLift K*B*fullPhysicalLift K)) :=
      trace_partialTranspose_pair _ _
    _ = _ := by
      rw [partialTranspose_fullLift_right,partialTranspose_fullLift_left,Matrix.trace_mul_comm]

 theorem trace_mul_liftedColumnProjector
    (A : Matrix (m×Fin N) (m×Fin N) ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (i : Fin N) :
    Matrix.trace (A*liftedColumnProjector V i)=(V.conjTranspose*A*V) i i := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,liftedColumnProjector,Matrix.of_apply,
    Matrix.conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

 theorem norm_trace_projector_le_action
    (A : Matrix (m×Fin N) (m×Fin N) ℂ)
    (V : Matrix (m×Fin N) (Fin N) ℂ) (a v : ℝ)
    (ha : 0≤a) (hv : 0≤v) (hA : L2ActionBound A a) (hV : L2ActionBound V v) (i : Fin N) :
    ‖Matrix.trace (A*liftedColumnProjector V i)‖≤a*v^2 := by
  rw [trace_mul_liftedColumnProjector]
  have hb := ((hV.conjTranspose hv).mul hA).mul hV
  have hcol := column_energy_le_action _ (v*a*v) hb i
  have hentry := (Finset.single_le_sum (f:=fun j=>‖(V.conjTranspose*A*V) j i‖^2)
    (fun j _=>sq_nonneg _) (Finset.mem_univ i)).trans hcol
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤v*a*v)).mp hentry
  exact hs.trans_eq (by ring)

 def partialTransposeBound (m : Type*) [Fintype m] (a : ℝ) : ℝ :=
    Real.sqrt ((Fintype.card m : ℝ)^3*a^2)

/-- A single real-channel projector costs a bounded coefficient, with no N. -/
theorem transpose_background_projector_bound (K : Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ) (V : Matrix (m×Fin N) (Fin N) ℂ)
    (a b v : ℝ) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v)
    (hD : L2ActionBound D a) (hK : L2ActionBound K b) (hV : L2ActionBound V v) (i : Fin N) :
    ‖Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*liftedColumnProjector V i)‖≤
      b^2*partialTransposeBound m a*v^2 := by
  have hL := l2ActionBound_fullPhysicalLift (n:=Fin N) K b hK
  have h := norm_trace_projector_le_action _ V (b*partialTransposeBound m a*b) v
    (by unfold partialTransposeBound; positivity) hv ((hL.mul (hD.physicalPartialTranspose ha)).mul hL) hV i
  exact h.trans_eq (by ring)

/-- The purely bounded background trace is linear in N. -/
theorem transpose_background_double_bound (K : Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hD : L2ActionBound D a) (hK : L2ActionBound K b) :
    ‖Matrix.trace (fullPhysicalLift K*physicalPartialTranspose D*fullPhysicalLift K*D)‖≤
      (N:ℝ)*(Fintype.card m : ℝ)*b^2*partialTransposeBound m a*a := by
  have hL := l2ActionBound_fullPhysicalLift (n:=Fin N) K b hK
  have h := norm_trace_le_action _ (b*partialTransposeBound m a*b*a)
    (by unfold partialTransposeBound; positivity) (((hL.mul (hD.physicalPartialTranspose ha)).mul hL).mul hD)
  exact h.trans_eq (by simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]; ring)

/-- Both mixed terms are bounded by the same rank-one estimate. -/
theorem transpose_background_sum_bound {k : ℕ} (K : Fin k → Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ) (V : Matrix (m×Fin N) (Fin N) ℂ)
    (f : Fin N → ℂ) (a v : ℝ) (b : Fin k → ℝ)
    (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (K r) (b r)) (hV : L2ActionBound V v) :
    ‖∑r,(Matrix.trace (fullPhysicalLift (K r)*physicalPartialTranspose D*fullPhysicalLift (K r)*D)+
      ∑i,f i*(Matrix.trace (fullPhysicalLift (K r)*physicalPartialTranspose D*fullPhysicalLift (K r)*
        liftedColumnProjector V i)+Matrix.trace (fullPhysicalLift (K r)*
        physicalPartialTranspose (liftedColumnProjector V i)*fullPhysicalLift (K r)*D)))‖≤
      ((Fintype.card m : ℝ)*partialTransposeBound m a*a*∑r,b r^2)*(N:ℝ)+
      (2*partialTransposeBound m a*v^2*∑r,b r^2)*(∑i,‖f i‖) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑r,((N:ℝ)*(Fintype.card m : ℝ)*b r^2*partialTransposeBound m a*a+
        ∑i,‖f i‖*(2*(b r^2*partialTransposeBound m a*v^2))) := by
      apply Finset.sum_le_sum
      intro r hr
      apply (norm_add_le _ _).trans
      apply add_le_add (transpose_background_double_bound (K r) D a (b r) ha (hb r) hD (hK r))
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,trace_transpose_contraction_symm (K r) (liftedColumnProjector V i) D]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_add_le _ _).trans ((add_le_add
        (transpose_background_projector_bound (K r) D V a (b r) v ha (hb r) hv hD (hK r) hV i)
        (transpose_background_projector_bound (K r) D V a (b r) v ha (hb r) hv hD (hK r) hV i)).trans_eq (by ring))
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum]
      ring

end PolynomialWigner
