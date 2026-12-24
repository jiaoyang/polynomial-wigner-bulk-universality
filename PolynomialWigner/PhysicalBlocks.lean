import PolynomialWigner.EntryPerturbation
import PolynomialWigner.SecondCumulantIdentity
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Physical blocks of the actual evaluated pencil

An algebra equivalence reorders the internal/physical product index and
turns full matrices into physical matrices of internal blocks. Hence the
coordinate covariance calculations and projected identity apply to the
actual generalized resolvent without changing matrix multiplication.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- Reorder the internal/physical indices and expose physical matrix blocks. -/
def physicalBlocks {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix (m × n) (m × n) ℂ ≃ₐ[ℂ] Matrix n n (Matrix m m ℂ) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.prodComm m n)).trans (Matrix.compAlgEquiv n m ℂ ℂ).symm

@[simp] theorem physicalBlocks_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix (m × n) (m × n) ℂ) (i j : n) (a b : m) :
    physicalBlocks T i j a b = T (a,i) (b,j) := rfl

/-- The random linear part of the pencil in physical-block coordinates. -/
def Pencil.physicalRandomPart {k d N : ℕ} (L : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  fun i j => ∑ r, X r i j • L.K r

/-- The full pencil becomes constant block diagonal minus its actual random
linear part under the algebra equivalence. -/
theorem Pencil.physicalBlocks_evaluate {k d N : ℕ} (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    physicalBlocks (L.evaluate z X) = physicalLift (L.constant z) - L.physicalRandomPart X := by
  ext i j a b
  by_cases hij : i = j <;>
    simp [physicalBlocks_apply,Pencil.evaluate,Pencil.physicalRandomPart,
      physicalLift,Matrix.diagonal_apply,hij,mul_comm,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply]

/-- The derivative directions have the same physical-block coordinates as
the covariance contractions. -/
theorem Pencil.physicalBlocks_entryLinearPart {k d N : ℕ} (L : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    physicalBlocks (L.entryLinearPart X) = L.physicalRandomPart X := by
  ext i j a b
  simp [Pencil.entryLinearPart,Pencil.physicalRandomPart,mul_comm,Finset.sum_apply,Pi.smul_apply,Matrix.sum_apply,Matrix.smul_apply]

/-- A direction supported in one input matrix has exactly its coefficient. -/
theorem Pencil.physicalRandomPart_single {k d N : ℕ} (L : Pencil k d)
    (r : Fin k) (B : Matrix (Fin N) (Fin N) ℂ) :
    L.physicalRandomPart (fun s => if s = r then B else 0) =
      fun i j => B i j • L.K r := by
  funext i j
  unfold Pencil.physicalRandomPart
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- Exact real-coordinate identification for an off-diagonal actual entry. -/
theorem Pencil.physicalBlocks_entryRealDirection {k d N : ℕ} (L : Pencil k d)
    (r : Fin k) (i j : Fin N) (hij : i < j) :
    physicalBlocks (L.entryLinearPart (entryRealDirection (r,⟨(i,j),le_of_lt hij⟩))) =
      realCoordinate (L.K r) i j := by
  rw [L.physicalBlocks_entryLinearPart]
  have heq : entryRealDirection (r,⟨(i,j),le_of_lt hij⟩) =
      fun s => if s = r then realCoordinate (1 : ℂ) i j else 0 :=
    funext (entryRealDirection_offdiagonal r i j hij)
  rw [heq,L.physicalRandomPart_single]
  ext p q a b
  simp [realCoordinate,Matrix.stdBasisMatrix,Matrix.of_apply]
  split_ifs <;> (try simp only [Matrix.zero_apply]) <;> ring

/-- Exact imaginary-coordinate identification; only the physical indices
change sign, and the internal coefficient is unchanged. -/
theorem Pencil.physicalBlocks_entryImaginaryDirection {k d N : ℕ} (L : Pencil k d)
    (r : Fin k) (i j : Fin N) (hij : i < j) :
    physicalBlocks (L.entryLinearPart (entryImaginaryDirection (r,⟨(i,j),le_of_lt hij⟩))) =
      imaginaryCoordinate (L.K r) i j := by
  rw [L.physicalBlocks_entryLinearPart]
  have heq : entryImaginaryDirection (r,⟨(i,j),le_of_lt hij⟩) =
      fun s => if s = r then imaginaryCoordinate (1 : ℂ) i j else 0 :=
    funext (entryImaginaryDirection_offdiagonal r i j hij)
  rw [heq,L.physicalRandomPart_single]
  ext p q a b
  simp [imaginaryCoordinate,Matrix.stdBasisMatrix,Matrix.of_apply]
  split_ifs <;> (try simp only [Matrix.zero_apply]) <;> ring

/-- The matrix inverse identity survives passage to physical blocks. -/
theorem Pencil.physicalBlock_resolvent_identity {k d N : ℕ} (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (h : IsUnit (L.evaluate z X)) :
    (physicalLift (L.constant z) - L.physicalRandomPart X) *
      physicalBlocks ((L.evaluate z X)⁻¹) = 1 := by
  rw [← L.physicalBlocks_evaluate]
  rw [← map_mul,← map_one (physicalBlocks (m := Fin (d+1)) (n := Fin N))]
  congr 1
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact Ring.mul_inverse_cancel _ h

/-- Normalized physical trace of the actual resolvent as a complex-linear map. -/
def physicalBlockMeanLinearMap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ :=
  (a • Matrix.traceLinearMap n ℂ (Matrix m m ℂ)).comp physicalBlocks.toLinearMap

@[simp] theorem physicalBlockMeanLinearMap_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (T : Matrix (m × n) (m × n) ℂ) :
    physicalBlockMeanLinearMap a T = physicalBlockMean a (physicalBlocks T) := rfl

/-- Taking the internal trace after the normalized physical trace gives the
usual normalized full-matrix trace, with no extra internal dimension factor. -/
theorem trace_physicalBlockMean {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (T : Matrix (m × n) (m × n) ℂ) :
    Matrix.trace (physicalBlockMean a (physicalBlocks T)) = a * Matrix.trace T := by
  simp [physicalBlockMean,Matrix.trace,Matrix.diag_apply,Matrix.sum_apply,
    Matrix.smul_apply,Finset.mul_sum,Fintype.sum_prod_type]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The scalar projected trace observable as a continuous real-linear map.
It is the concrete observable used by the certified resolvent jets. -/
def projectedPhysicalTrace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B : Matrix m m ℂ) :
    Matrix (m × n) (m × n) ℂ →L[ℝ] ℂ :=
  (((Matrix.traceLinearMap m ℂ ℂ).comp (LinearMap.mulLeft ℂ B)).comp
    (physicalBlockMeanLinearMap (m := m) (n := n) a)).restrictScalars ℝ |>.toContinuousLinearMap

@[simp] theorem projectedPhysicalTrace_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B : Matrix m m ℂ)
    (T : Matrix (m × n) (m × n) ℂ) :
    projectedPhysicalTrace a B T = Matrix.trace (B * physicalBlockMean a (physicalBlocks T)) := rfl

/-- The projected scalar observable is also the ordinary full-matrix trace
against the lifted internal test matrix. -/
theorem projectedPhysicalTrace_eq_full_trace {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : ℂ) (B : Matrix m m ℂ)
    (T : Matrix (m × n) (m × n) ℂ) :
    projectedPhysicalTrace a B T =
      a * Matrix.trace (physicalBlocks.symm (physicalLift B) * T) := by
  rw [← trace_physicalBlockMean a (physicalBlocks.symm (physicalLift B) * T)]
  rw [map_mul,AlgEquiv.apply_symm_apply,physicalBlockMean_physicalLift_mul]
  rfl

/-- The actual generalized resolvent, expressed in physical blocks. -/
def Pencil.physicalResolvent {k d N : ℕ} (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  physicalBlocks ((L.evaluate z X)⁻¹)

/-- The actual two-resolvent word in physical blocks. -/
def Pencil.physicalTwoResolvent {k d N : ℕ} (L : Pencil k d) (zs zt : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (Ba : InternalMatrix d) :
    Matrix (Fin N) (Fin N) (InternalMatrix d) :=
  L.physicalResolvent zs X * physicalLift Ba * L.physicalResolvent zt X

/-- The projected Dyson/cumulant identity for the actual evaluated pencil.
The remaining covariance decomposition is exactly the finite real or complex
coordinate identity proved in `Covariance`; every resolvent and random-entry
term here is tied to `Pencil.evaluate`. -/
theorem Pencil.actual_projected_coordinate_identity {k d N : ℕ} (L : Pencil k d)
    {ι : Type*} [Fintype ι] (a : ℂ) (c : ι → ℂ)
    (U : ι → Matrix (Fin N) (Fin N) (InternalMatrix d))
    (S : InternalMatrix d →ₗ[ℂ] InternalMatrix d)
    (Err : Matrix (Fin N) (Fin N) (InternalMatrix d) → Matrix (Fin N) (Fin N) (InternalMatrix d))
    (hCov : ∀ T, coordinateCovariance c U T = physicalLift (S (physicalBlockMean a T)) + Err T)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (Ms Mt Ba Bb D : InternalMatrix d) (zs zt E F : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hs : IsUnit (L.evaluate zs X))
    (hDyson : Ms * (L.K₀-E•distinguished d-S Ms) = 1)
    (hD : D-S (Mt*D*Ms) = Bb) :
    let Gs := L.physicalResolvent zs X
    let Gt := L.physicalResolvent zt X
    let Y := L.physicalTwoResolvent zs zt X Ba
    Matrix.trace (Bb * physicalBlockMean a Y) * F =
      (Matrix.trace (D*Ms*Ba*physicalBlockMean a Gt) +
        Matrix.trace (D*Ms*projectedDysonError S (distinguished d) Ms Mt (physicalBlockMean a Gs)
          (physicalBlockMean a Gt) (physicalBlockMean a Y)
          (physicalBlockMean a (Err Gs*Y+Err Y*Gt)) zs E)) * F +
      Matrix.trace (D*Ms*(physicalBlockMean a (L.physicalRandomPart X*Y) -
        physicalBlockMean a (∑ i, c i • (U i * (Gs*U i*Y+Y*U i*Gt))))) * F := by
  exact projected_dyson_coordinate_identity a c U S Err hCov hS L.K₀ (distinguished d)
    Ms Mt Ba Bb D zs E F (L.physicalRandomPart X) (L.physicalResolvent zs X)
    (L.physicalResolvent zt X) (L.physicalTwoResolvent zs zt X Ba)
    (L.physicalBlock_resolvent_identity zs X hs) rfl hDyson hD

end PolynomialWigner
