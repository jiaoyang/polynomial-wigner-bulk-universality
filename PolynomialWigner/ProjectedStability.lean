import PolynomialWigner.Algebra
import PolynomialWigner.Regularity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The transposed stability equation

The trace pairing identifies matrices with their algebraic dual.  The finite
dimensional Fredholm alternative then solves equation (3.32) on the regular
subspace.  The resulting solution operator is linear and bounded.
-/

noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bilinear trace pairing, with no complex conjugation. -/
def matrixTraceDual : Matrix n n ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix n n ℂ) where
  toFun D :=
    { toFun := fun R => Matrix.trace (R * D)
      map_add' := by intros; simp [add_mul]
      map_smul' := by intros; simp [smul_mul_assoc] }
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_smul_comm]

@[simp] theorem matrixTraceDual_apply (D R : Matrix n n ℂ) :
    matrixTraceDual D R = Matrix.trace (R * D) := rfl

theorem trace_stdBasisMatrix_mul (i j : n) (D : Matrix n n ℂ) :
    Matrix.trace (Matrix.stdBasisMatrix i j 1 * D) = D j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.stdBasisMatrix, ite_and]

theorem matrixTraceDual_injective :
    Function.Injective (matrixTraceDual : Matrix n n ℂ →ₗ[ℂ] _) := by
  intro A B h
  ext i j
  have h' := LinearMap.congr_fun h (Matrix.stdBasisMatrix j i 1)
  simpa only [matrixTraceDual_apply, trace_stdBasisMatrix_mul] using h'

theorem matrixTraceDual_surjective :
    Function.Surjective (matrixTraceDual : Matrix n n ℂ →ₗ[ℂ] _) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    matrixTraceDual_injective
  exact (Subspace.dual_finrank_eq :
    Module.finrank ℂ (Module.Dual ℂ (Matrix n n ℂ)) =
      Module.finrank ℂ (Matrix n n ℂ)).symm

/-- The Fredholm alternative expressed in the matrix trace pairing. -/
theorem exists_solution_of_trace_annihilates_kernel
    (A At : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hadjoint : ∀ R D, Matrix.trace (A R * D) = Matrix.trace (R * At D))
    (B : Matrix n n ℂ)
    (hB : ∀ R, A R = 0 → Matrix.trace (R * B) = 0) :
    ∃ D, At D = B := by
  have hmem : matrixTraceDual B ∈ (LinearMap.ker A).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro R hR
    exact hB R hR
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ell, hell⟩ := hmem
  obtain ⟨D, rfl⟩ := matrixTraceDual_surjective ell
  refine ⟨D, matrixTraceDual_injective ?_⟩
  ext R
  have h := LinearMap.congr_fun hell R
  change Matrix.trace (A R * D) = Matrix.trace (R * B) at h
  exact (hadjoint R D).symm.trans h

/-- The original stability map, as a linear map. -/
def stabilityLinear (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Ms Mt : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun R := R - Ms * S R * Mt
  map_add' := by intros; simp [mul_add, add_mul]; abel
  map_smul' := by intros; simp [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The transpose of stability under the bilinear trace pairing. -/
def transposedStability (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Ms Mt : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun D := D - S (Mt * D * Ms)
  map_add' := by intros; simp [mul_add, add_mul]; abel
  map_smul' := by intros; simp [mul_smul_comm, smul_mul_assoc, smul_sub]

theorem stability_trace_adjoint
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (Ms Mt R D : Matrix n n ℂ) :
    Matrix.trace (stabilityLinear S Ms Mt R * D) =
      Matrix.trace (R * transposedStability S Ms Mt D) := by
  change Matrix.trace ((R - Ms * S R * Mt) * D) =
    Matrix.trace (R * (D - S (Mt * D * Ms)))
  simp only [sub_mul, mul_sub, Matrix.trace_sub]
  congr 1
  calc
    Matrix.trace (Ms * S R * Mt * D) = Matrix.trace (S R * (Mt * D * Ms)) := by
      simpa only [mul_assoc] using Matrix.trace_mul_comm Ms (S R * Mt * D)
    _ = _ := hS R (Mt * D * Ms)

/-- The regular-observable solvability claim (3.32). -/
theorem transposedStability_solvable
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (Ms Mt P B : Matrix n n ℂ)
    (hker : ∀ R, stabilityLinear S Ms Mt R = 0 → ∃ c : ℂ, R = c • P)
    (hB : Matrix.trace (P * B) = 0) :
    ∃ D, D - S (Mt * D * Ms) = B := by
  apply exists_solution_of_trace_annihilates_kernel (stabilityLinear S Ms Mt)
    (transposedStability S Ms Mt) (stability_trace_adjoint S hS Ms Mt) B
  intro R hR
  obtain ⟨c, rfl⟩ := hker R hR
  simp [smul_mul_assoc, hB]

omit [DecidableEq n] in
/-- A fixed finite dimensional linear equation has a uniformly bounded linear
right inverse on its range; the constant does not depend on the datum. -/
theorem matrix_linear_range_bounded_right_inverse
    (A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ∃ Q : LinearMap.range A →ₗ[ℂ] Matrix n n ℂ, ∃ C : ℝ, 0 < C ∧
      (∀ B, A (Q B) = B) ∧ (∀ B, ‖Q B‖ ≤ C * ‖(B : Matrix n n ℂ)‖) := by
  obtain ⟨Q, hQ⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    A.range_rangeRestrict
  let Qc := LinearMap.toContinuousLinearMap Q
  refine ⟨Q, ‖Qc‖ + 1, by positivity, ?_, ?_⟩
  · intro B
    exact congrArg Subtype.val (LinearMap.congr_fun hQ B)
  · intro B
    have h := Qc.le_opNorm B
    change ‖Q B‖ ≤ ‖Qc‖ * ‖(B : Matrix n n ℂ)‖ at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The uniform norm estimate for the solutions of (3.32). -/
theorem transposedStability_solvable_bounded
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (Ms Mt P : Matrix n n ℂ)
    (hker : ∀ R, stabilityLinear S Ms Mt R = 0 → ∃ c : ℂ, R = c • P) :
    ∃ C : ℝ, 0 < C ∧ ∀ B, Matrix.trace (P * B) = 0 →
      ∃ D, D - S (Mt * D * Ms) = B ∧ ‖D‖ ≤ C * ‖B‖ := by
  obtain ⟨Q, C, hC, hQ, hnorm⟩ :=
    matrix_linear_range_bounded_right_inverse (transposedStability S Ms Mt)
  refine ⟨C, hC, fun B hB => ?_⟩
  have hmem : B ∈ LinearMap.range (transposedStability S Ms Mt) :=
    transposedStability_solvable S hS Ms Mt P B hker hB
  exact ⟨Q ⟨B, hmem⟩, hQ ⟨B, hmem⟩, hnorm ⟨B, hmem⟩⟩

/-- Both mixed-sign equations follow from the concrete condition (S). -/
theorem ConditionS.transposedStability_bounded {k d : ℕ}
    {L : Pencil k d} {b : BoundaryData d} (h : ConditionS L b) :
    (∃ C : ℝ, 0 < C ∧ ∀ B, Matrix.trace (b.P * B) = 0 →
      ∃ D, D - L.variance (b.minus * D * b.plus) = B ∧ ‖D‖ ≤ C * ‖B‖) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ B, Matrix.trace (b.P * B) = 0 →
      ∃ D, D - L.variance (b.plus * D * b.minus) = B ∧ ‖D‖ ≤ C * ‖B‖) := by
  constructor
  · exact transposedStability_solvable_bounded (varianceMap L.K)
      (varianceMap_trace_symmetry L.K) b.plus b.minus b.P (fun R hR => (h.1 R).mp hR)
  · exact transposedStability_solvable_bounded (varianceMap L.K)
      (varianceMap_trace_symmetry L.K) b.minus b.plus b.P (fun R hR => (h.2.1 R).mp hR)

/-- If the stability operator is injective, its transpose is solvable for
every datum, with a single bound. This applies to the same-sign boundary. -/
theorem transposedStability_bounded_of_injective
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (Ms Mt : Matrix n n ℂ)
    (hinj : Function.Injective (stabilityLinear S Ms Mt)) :
    ∃ C : ℝ, 0 < C ∧ ∀ B,
      ∃ D, D - S (Mt * D * Ms) = B ∧ ‖D‖ ≤ C * ‖B‖ := by
  obtain ⟨C, hC, h⟩ := transposedStability_solvable_bounded S hS Ms Mt 0
    (fun R hR => ⟨0, by simpa using hinj (hR.trans (map_zero _).symm)⟩)
  exact ⟨C, hC, fun B => h B (by simp)⟩

end PolynomialWigner
