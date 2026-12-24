import PolynomialWigner.SpectralInteractionContractions
import PolynomialWigner.PhysicalPartialTransposeL2

/-! Deterministic bounds for the background terms in Lemma 4.6. Every
constant below is independent of the physical size. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000
variable {m n l ι : Type*} [Fintype m] [Fintype n] [Fintype l] [Fintype ι]

 theorem L2ActionBound.smul {A : Matrix m n ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (c : ℂ) : L2ActionBound (c • A) (‖c‖*C) := by
  intro x
  simpa only [Matrix.smul_mulVec_assoc,Pi.smul_apply,norm_smul,mul_pow,←Finset.mul_sum,
    mul_assoc] using mul_le_mul_of_nonneg_left (hA x) (sq_nonneg ‖c‖)

 theorem L2ActionBound.sum (A : ι → Matrix m n ℂ) (C : ι → ℝ)
    (hA : ∀a,L2ActionBound (A a) (C a)) :
    L2ActionBound (∑a,A a) (Real.sqrt ((Fintype.card ι : ℝ)*∑a,C a^2)) := by
  intro x
  rw [Real.sq_sqrt (by positivity)]
  have hm (i : m) : (∑a,A a).mulVec x i=∑a,(A a).mulVec x i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
    exact Finset.sum_comm
  simp only [hm]
  calc
    _ ≤ ∑i,(Fintype.card ι : ℝ)*∑a,‖(A a).mulVec x i‖^2 :=
      Finset.sum_le_sum fun i _=>norm_sum_sq_le_card_sum _
    _ = (Fintype.card ι : ℝ)*∑a,∑i,‖(A a).mulVec x i‖^2 := by
      rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ (Fintype.card ι : ℝ)*∑a,C a^2*(∑j,‖x j‖^2) := by
      gcongr with a ha
      exact hA a x
    _ = _ := by rw [←Finset.sum_mul,mul_assoc]

/-- Rectangular trace Cauchy--Schwarz. -/
theorem norm_trace_rectangular_mul_le (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖Matrix.trace (A*B)‖≤rectangularHS A*rectangularHS B := by
  calc
    _ ≤ ∑i,∑j,‖A i j‖*‖B j i‖ := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>
        (norm_sum_le _ _).trans_eq (by simp only [norm_mul]))
    _ ≤ _ := by
      have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (m×n))
        (fun p=>‖A p.1 p.2‖) (fun p=>‖B p.2 p.1‖)
      simp only [Fintype.sum_prod_type] at h
      rw [Finset.sum_comm (f:=fun i:m=>fun j:n=>‖B j i‖^2)] at h
      exact h

variable [DecidableEq m] [DecidableEq n]

/-- An actual column has bounded total energy. -/
theorem column_energy_le_action (V : Matrix m n ℂ) (C : ℝ)
    (hV : L2ActionBound V C) (i : n) : (∑a,‖V a i‖^2)≤C^2 := by
  simpa [Matrix.mulVec_single_one,Pi.single_apply,apply_ite] using hV (Pi.single i 1)

 theorem norm_trace_le_action (A : Matrix n n ℂ) (C : ℝ)
    (hC : 0≤C) (hA : L2ActionBound A C) :
    ‖Matrix.trace A‖≤(Fintype.card n : ℝ)*C := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑i:n,C := by
      apply Finset.sum_le_sum
      intro i hi
      apply (sq_le_sq₀ (norm_nonneg _) hC).mp
      exact (Finset.single_le_sum (f:=fun j=>‖A j i‖^2)
        (fun j _=>sq_nonneg _) (Finset.mem_univ i)).trans (column_energy_le_action A C hA i)
    _ = _ := by simp

variable {N : ℕ}

def internalTraceBound (K : Matrix m m ℂ) (C : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card m : ℝ)^2*∑a,∑b,(‖K a b‖*C)^2)

 theorem fullInternalTrace_eq_blocks (K : Matrix m m ℂ)
    (A : Matrix (m×Fin N) (m×Fin N) ℂ) :
    fullInternalTrace K A=∑a,∑b,K a b • (Matrix.of fun i j=>A (b,i) (a,j)) := by
  ext i j
  simp only [fullInternalTrace_apply,physicalTraceMatrix,Matrix.of_apply,Matrix.traceLinearMap_apply,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,physicalBlocks_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]

 theorem L2ActionBound.fullInternalTrace (K : Matrix m m ℂ)
    {A : Matrix (m×Fin N) (m×Fin N) ℂ} {C : ℝ} (hA : L2ActionBound A C) :
    L2ActionBound (PolynomialWigner.fullInternalTrace K A) (internalTraceBound K C) := by
  rw [fullInternalTrace_eq_blocks]
  have h := L2ActionBound.sum
    (fun p:m×m=>K p.1 p.2 • (Matrix.of fun i j=>A (p.2,i) (p.1,j)))
    (fun p:m×m=>‖K p.1 p.2‖*C) (fun p=>(hA.internalBlock p.2 p.1).smul (K p.1 p.2))
  simpa only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,internalTraceBound,pow_two] using h

 theorem liftedColumnMatrix_energy_le (V : Matrix (m×Fin N) (Fin N) ℂ)
    (C : ℝ) (hV : L2ActionBound V C) (i : Fin N) :
    entryEnergy (liftedColumnMatrix V i)≤C^2 := by
  have h := column_energy_le_action V C hV i
  simp only [Fintype.sum_prod_type] at h
  rw [Finset.sum_comm] at h
  exact h

/-- A bounded operator paired with an internally contracted spectral projector
costs only the energy of one lifted eigenvector. -/
theorem internalTrace_projector_background_bound (A : Matrix (Fin N) (Fin N) ℂ)
    (K : Matrix m m ℂ) (V : Matrix (m×Fin N) (Fin N) ℂ)
    (a b v : ℝ) (ha : 0≤a) (hb : 0≤b) (hv : 0≤v)
    (hA : L2ActionBound A a) (hK : L2ActionBound K b) (hV : L2ActionBound V v)
    (i : Fin N) :
    ‖Matrix.trace (A*fullInternalTrace K (liftedColumnProjector V i))‖≤a*b*v^2 := by
  rw [fullInternalTrace_apply,physicalTraceMatrix_liftedProjector]
  let U := liftedColumnMatrix V i
  have hs : ‖Matrix.trace ((A*U)*(K.transpose*U.conjTranspose))‖≤
      (a*rectangularHS U)*(b*rectangularHS U) := by
    apply (norm_trace_rectangular_mul_le _ _).trans
    apply mul_le_mul (rectangularHS_mul_le _ _ ha hA) _
      (rectangularHS_nonneg _) (mul_nonneg ha (rectangularHS_nonneg _))
    simpa only [rectangularHS_conjTranspose] using
      rectangularHS_mul_le K.transpose U.conjTranspose hb (hK.transpose hb)
  have he : Matrix.trace (A*(U*K.transpose*U.conjTranspose))=
      Matrix.trace ((A*U)*(K.transpose*U.conjTranspose)) := by simp only [Matrix.mul_assoc]
  change ‖Matrix.trace (A*(U*K.transpose*U.conjTranspose))‖≤_
  rw [he]
  apply hs.trans
  calc
    _ = a*b*entryEnergy U := by rw [←rectangularHS_sq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (liftedColumnMatrix_energy_le V v hV i) (mul_nonneg ha hb)

/-- The unnormalized interaction background has exactly one squared spectral
weight and no hidden physical-dimension factor. -/
theorem interaction_background_sum_bound {k : ℕ} (K : Fin k → Matrix m m ℂ)
    (D : Matrix (m×Fin N) (m×Fin N) ℂ) (V : Matrix (m×Fin N) (Fin N) ℂ)
    (g : Fin N → ℂ) (a v : ℝ) (b : Fin k → ℝ)
    (ha : 0≤a) (hv : 0≤v) (hb : ∀r,0≤b r)
    (hD : L2ActionBound D a) (hK : ∀r,L2ActionBound (K r) (b r))
    (hV : L2ActionBound V v) :
    ‖∑r,∑i,g i^2*Matrix.trace (fullInternalTrace (K r) D*
      fullInternalTrace (K r) (liftedColumnProjector V i))‖≤
      (∑r,internalTraceBound (K r) a*b r*v^2)*(∑i,‖g i‖^2) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑r,∑i,‖g i‖^2*(internalTraceBound (K r) a*b r*v^2) := by
      apply Finset.sum_le_sum
      intro r hr
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left
        (internalTrace_projector_background_bound (fullInternalTrace (K r) D) (K r) V
          (internalTraceBound (K r) a) (b r) v (Real.sqrt_nonneg _) (hb r) hv
          (hD.fullInternalTrace (K r)) (hK r) hV i) (sq_nonneg _)
    _ = _ := by simp only [←Finset.sum_mul,←Finset.mul_sum]; ring

end PolynomialWigner
