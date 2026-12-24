import PolynomialWigner.Covariance
import PolynomialWigner.ProjectedIdentity

/-!
# From differentiated resolvent words to the projected Dyson defect

Physical matrices have internal matrix blocks. The normalized physical trace
is retained explicitly. The finite second-cumulant contraction produces the
two self-energy terms and an explicit covariance error; the matrix resolvent
identity then identifies the remaining defect as the random-entry term minus
this exact differentiated contraction.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

section PhysicalBlockTrace
variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [Algebra ℂ R]

/-- Normalized trace over the physical indices, preserving internal matrices. -/
def physicalBlockMean (a : ℂ) (T : Matrix n n R) : R := a • Matrix.trace T

/-- The constant internal matrix acting at every physical site. -/
def physicalLift (A : R) : Matrix n n R := Matrix.diagonal (fun _ => A)

@[simp] theorem physicalBlockMean_add (a : ℂ) (T U : Matrix n n R) :
    physicalBlockMean a (T+U) = physicalBlockMean a T + physicalBlockMean a U := by
  simp [physicalBlockMean]

@[simp] theorem physicalBlockMean_sub (a : ℂ) (T U : Matrix n n R) :
    physicalBlockMean a (T-U) = physicalBlockMean a T - physicalBlockMean a U := by
  simp [physicalBlockMean,smul_sub]

@[simp] theorem physicalBlockMean_physicalLift_mul (a : ℂ) (A : R) (T : Matrix n n R) :
    physicalBlockMean a (physicalLift A * T) = A * physicalBlockMean a T := by
  simp [physicalBlockMean,physicalLift,Matrix.trace,Matrix.mul_apply,
    Matrix.diagonal_apply,Finset.mul_sum,mul_smul_comm]

@[simp] theorem physicalBlockMean_mul_physicalLift (a : ℂ) (A : R) (T : Matrix n n R) :
    physicalBlockMean a (T * physicalLift A) = physicalBlockMean a T * A := by
  simp [physicalBlockMean,physicalLift,Matrix.trace,Matrix.mul_apply,
    Matrix.diagonal_apply,Finset.sum_mul,smul_mul_assoc]

/-- Finite covariance operator from the actual coordinate directions. -/
def coordinateCovariance {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (U : ι → Matrix n n R) (T : Matrix n n R) : Matrix n n R :=
  ∑ i, c i • (U i * T * U i)

/-- The derivative of `Gs B Gt` has two terms. Contracting the external
coordinate produces one covariance operator for each differentiated resolvent. -/
theorem two_resolvent_coordinate_contraction {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (U : ι → Matrix n n R) (Gs Y Gt : Matrix n n R) :
    (∑ i, c i • (U i * (Gs * U i * Y + Y * U i * Gt))) =
      coordinateCovariance c U Gs * Y + coordinateCovariance c U Y * Gt := by
  simp only [coordinateCovariance,mul_add,smul_add,Finset.sum_add_distrib,
    Finset.sum_mul,smul_mul_assoc,Matrix.mul_assoc]

/-- Partial trace of the second-cumulant contraction, with its full covariance
error retained. No local-law bound is used by this algebraic step. -/
theorem two_resolvent_partial_trace_contraction {ι : Type*} [Fintype ι]
    (a : ℂ) (c : ι → ℂ) (U : ι → Matrix n n R)
    (S : R →ₗ[ℂ] R) (Err : Matrix n n R → Matrix n n R)
    (hCov : ∀ T, coordinateCovariance c U T = physicalLift (S (physicalBlockMean a T)) + Err T)
    (Gs Y Gt : Matrix n n R) :
    physicalBlockMean a (∑ i, c i • (U i * (Gs * U i * Y + Y * U i * Gt))) =
      S (physicalBlockMean a Gs) * physicalBlockMean a Y +
      S (physicalBlockMean a Y) * physicalBlockMean a Gt +
      physicalBlockMean a (Err Gs * Y + Err Y * Gt) := by
  rw [two_resolvent_coordinate_contraction,hCov Gs,hCov Y]
  simp only [add_mul,physicalBlockMean_add,physicalBlockMean_physicalLift_mul]
  abel

/-- The unexpanded random-entry term in the two-resolvent equation. -/
theorem two_resolvent_random_entry_identity (a : ℂ) (A Ba : R)
    (H Gs Gt Y : Matrix n n R)
    (hGs : (physicalLift A - H) * Gs = 1)
    (hY : Y = Gs * physicalLift Ba * Gt) :
    A * physicalBlockMean a Y - Ba * physicalBlockMean a Gt =
      physicalBlockMean a (H * Y) := by
  have heq : physicalLift A * Y - physicalLift Ba * Gt = H * Y := by
    have h := congrArg (fun T => T * physicalLift Ba * Gt) hGs
    simp only [one_mul,sub_mul,Matrix.mul_assoc] at h
    rw [hY]
    simp only [Matrix.mul_assoc]
    change physicalLift A * (Gs * (physicalLift Ba * Gt)) -
      physicalLift Ba * Gt = H * (Gs * (physicalLift Ba * Gt))
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using (sub_eq_iff_eq_add.mp h))
  have h := congrArg (physicalBlockMean a) heq
  simpa only [physicalBlockMean_sub,physicalBlockMean_physicalLift_mul] using h

/-- The full pointwise cumulant defect, now tied to the actual random-entry
term and the differentiated two-resolvent coordinate sums. -/
theorem two_resolvent_block_defect {ι : Type*} [Fintype ι]
    (a : ℂ) (c : ι → ℂ) (U : ι → Matrix n n R)
    (S : R →ₗ[ℂ] R) (Err : Matrix n n R → Matrix n n R)
    (hCov : ∀ T, coordinateCovariance c U T = physicalLift (S (physicalBlockMean a T)) + Err T)
    (A Ba : R) (H Gs Gt Y : Matrix n n R)
    (hGs : (physicalLift A - H) * Gs = 1) (hY : Y = Gs * physicalLift Ba * Gt) :
    A * physicalBlockMean a Y - Ba * physicalBlockMean a Gt -
      S (physicalBlockMean a Gs) * physicalBlockMean a Y -
      S (physicalBlockMean a Y) * physicalBlockMean a Gt -
      physicalBlockMean a (Err Gs * Y + Err Y * Gt) =
    physicalBlockMean a (H * Y) -
      physicalBlockMean a (∑ i, c i • (U i * (Gs * U i * Y + Y * U i * Gt))) := by
  rw [two_resolvent_partial_trace_contraction a c U S Err hCov,
    ← two_resolvent_random_entry_identity a A Ba H Gs Gt Y hGs hY]
  abel

end PhysicalBlockTrace

section ExplicitCovarianceErrors
variable {n R : Type*} [Fintype n] [LinearOrder n] [Ring R] [Algebra ℂ R]

/-- The physical-transpose and diagonal correction in the real symmetry class. -/
def realCovarianceError (a : ℂ) (K : R) (v : n → ℂ) (T : Matrix n n R) : Matrix n n R :=
  a • (Matrix.of (fun i j => K * T j i * K) +
    Matrix.diagonal (fun i => (v i - 2) • (K * T i i * K)))

/-- The diagonal correction in the complex class; there is no transpose term. -/
def complexCovarianceError (a : ℂ) (K : R) (v : n → ℂ) (T : Matrix n n R) : Matrix n n R :=
  a • Matrix.diagonal (fun i => (v i - 1) • (K * T i i * K))

/-- The exact real covariance channel in normalized physical-trace notation. -/
theorem real_covariance_mean_error (a : ℂ) (K : R) (v : n → ℂ) (T : Matrix n n R) :
    a • realCovarianceSum K v T =
      physicalLift (K * physicalBlockMean a T * K) + realCovarianceError a K v T := by
  rw [real_covariance_channels]
  simp only [realCovarianceError,physicalBlockMean,physicalLift,Matrix.trace,
    Matrix.diag_apply,smul_add,mul_smul_comm,smul_mul_assoc]
  have hd : a • Matrix.diagonal (fun _ : n => K * (∑ j, T j j) * K) =
      Matrix.diagonal (fun _ : n => a • (K * (∑ j, T j j) * K)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [hd]
  abel

/-- The exact complex covariance channel in normalized physical-trace notation. -/
theorem complex_covariance_mean_error (a : ℂ) (K : R) (v : n → ℂ) (T : Matrix n n R) :
    a • complexCovarianceSum K v T =
      physicalLift (K * physicalBlockMean a T * K) + complexCovarianceError a K v T := by
  rw [complex_covariance_channels]
  simp only [complexCovarianceError,physicalBlockMean,physicalLift,Matrix.trace,
    Matrix.diag_apply,smul_add,mul_smul_comm,smul_mul_assoc]
  congr 1
  ext i j
  simp [Matrix.diagonal_apply]

end ExplicitCovarianceErrors

section ProjectedEntryDefect
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Projected Dyson identity with the defect expressed as the original random
entry term minus the genuine second-cumulant differentiated coordinate sum.
This is the exact identity to which the proved entry-conditioning expansion
and cut-trace estimates apply. -/
theorem projected_dyson_coordinate_identity {ι : Type*} [Fintype ι]
    (a : ℂ) (c : ι → ℂ) (U : ι → Matrix n n (Matrix m m ℂ))
    (S : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)
    (Err : Matrix n n (Matrix m m ℂ) → Matrix n n (Matrix m m ℂ))
    (hCov : ∀ T, coordinateCovariance c U T = physicalLift (S (physicalBlockMean a T)) + Err T)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (K J Ms Mt Ba Bb D : Matrix m m ℂ) (z E F : ℂ)
    (H Gs Gt Y : Matrix n n (Matrix m m ℂ))
    (hGs : (physicalLift (K-z•J) - H) * Gs = 1)
    (hY : Y = Gs * physicalLift Ba * Gt)
    (hDyson : Ms * (K-E•J-S Ms) = 1) (hD : D-S (Mt*D*Ms) = Bb) :
    Matrix.trace (Bb * physicalBlockMean a Y) * F =
      (Matrix.trace (D*Ms*Ba*physicalBlockMean a Gt) +
        Matrix.trace (D*Ms*projectedDysonError S J Ms Mt (physicalBlockMean a Gs)
          (physicalBlockMean a Gt) (physicalBlockMean a Y)
          (physicalBlockMean a (Err Gs*Y+Err Y*Gt)) z E)) * F +
      Matrix.trace (D*Ms*(physicalBlockMean a (H*Y) -
        physicalBlockMean a (∑ i, c i • (U i * (Gs*U i*Y+Y*U i*Gt))))) * F := by
  have h := projected_dyson_identity_test S hS K J Ms Mt (physicalBlockMean a Gs)
    (physicalBlockMean a Gt) (physicalBlockMean a Y) Ba Bb D
    (physicalBlockMean a (Err Gs*Y+Err Y*Gt)) z E F hDyson hD
  unfold twoResolventDefect at h
  rw [two_resolvent_block_defect a c U S Err hCov (K-z•J) Ba H Gs Gt Y hGs hY] at h
  exact h

end ProjectedEntryDefect
end PolynomialWigner
