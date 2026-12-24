import PolynomialWigner.ActualTraceSizeMoments
import PolynomialWigner.ActualDysonCumulants

/-! Deterministic estimates for the actual projected covariance source. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

section BlockBounds
variable {n R : Type*} [Fintype n] [DecidableEq n] [NormedRing R] [NormedAlgebra ℂ R]

omit [DecidableEq n] [NormedAlgebra ℂ R] in
theorem physicalBlockEnergy_transpose (A : Matrix n n R) :
    physicalBlockEnergy A.transpose = physicalBlockEnergy A := by
  unfold physicalBlockEnergy
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- Blockwise Hilbert--Schmidt Cauchy--Schwarz for the physical partial trace. -/
theorem norm_physicalBlockMean_mul_le (a : ℂ) (A B : Matrix n n R) :
    ‖physicalBlockMean a (A*B)‖ ≤ ‖a‖*Real.sqrt (physicalBlockEnergy A)*
      Real.sqrt (physicalBlockEnergy B) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun ij => ‖A ij.1 ij.2‖) (fun ij => ‖B ij.2 ij.1‖)
  simp only [Fintype.sum_prod_type] at hcs
  have he : (∑ i, ∑ j, ‖B j i‖^2) = physicalBlockEnergy B := by
    rw [Finset.sum_comm]
    rfl
  rw [he] at hcs
  unfold physicalBlockMean
  rw [norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg a))
  calc
    _ ≤ ‖a‖*(∑ i, ∑ j, ‖A i j‖*‖B j i‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => norm_mul_le _ _))
    _ ≤ ‖a‖*(Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) :=
      mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
    _ = _ := by ring

omit [DecidableEq n] [NormedAlgebra ℂ R] in
/-- Pointwise block norm comparison yields the corresponding energy comparison. -/
theorem sqrt_physicalBlockEnergy_le {A B : Matrix n n R} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖A i j‖ ≤ C*‖B i j‖) :
    Real.sqrt (physicalBlockEnergy A) ≤ C*Real.sqrt (physicalBlockEnergy B) := by
  calc
    _ ≤ Real.sqrt (C^2*physicalBlockEnergy B) := by
      apply Real.sqrt_le_sqrt
      unfold physicalBlockEnergy
      simp only [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]

omit [DecidableEq n] [NormedAlgebra ℂ R] in
/-- Multiplying every block on both sides by the same fixed coefficient costs
only its squared norm, including the physical-transpose channel. -/
theorem sqrt_physicalBlockEnergy_sandwich_transpose (K : R) (A : Matrix n n R) :
    Real.sqrt (physicalBlockEnergy (Matrix.of (fun i j => K*A j i*K))) ≤
      ‖K‖^2*Real.sqrt (physicalBlockEnergy A) := by
  rw [←physicalBlockEnergy_transpose A]
  apply sqrt_physicalBlockEnergy_le (sq_nonneg _)
  intro i j
  change ‖K*A j i*K‖ ≤ ‖K‖^2*‖A j i‖
  apply ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq
  ring

/-- The diagonal variance correction obeys the same energy bound as the
transpose term, even though its number of nonzero blocks is only linear. -/
theorem sqrt_physicalBlockEnergy_diagonal_sandwich (K : R) (v : n → ℂ)
    (A : Matrix n n R) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i, ‖v i‖ ≤ V) :
    Real.sqrt (physicalBlockEnergy (Matrix.diagonal (fun i => v i • (K*A i i*K)))) ≤
      (V*‖K‖^2)*Real.sqrt (physicalBlockEnergy A) := by
  apply sqrt_physicalBlockEnergy_le (by positivity)
  intro i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,norm_smul]
    calc
      ‖v i‖*‖K*A i i*K‖ ≤ V*((‖K‖*‖A i i‖)*‖K‖) :=
        mul_le_mul (hv i) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _) hV
      _ = _ := by ring
  · simp only [Matrix.diagonal_apply,if_neg h,norm_zero]
    positivity

omit [DecidableEq n] in
@[simp] theorem physicalBlockMean_smul (a c : ℂ) (T : Matrix n n R) :
    physicalBlockMean a (c • T) = c • physicalBlockMean a T := by
  simp only [physicalBlockMean,Matrix.trace_smul,smul_comm a c]

end BlockBounds

section CovarianceBounds
variable {n R : Type*} [Fintype n] [LinearOrder n] [NormedRing R] [NormedAlgebra ℂ R]

/-- The actual transpose plus diagonal covariance correction satisfies a
normalized Hilbert--Schmidt bound, without any probabilistic estimate. -/
theorem norm_realCovarianceError_pair_le (a : ℂ) (K : R) (v : n → ℂ)
    (A B : Matrix n n R) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i, ‖v i-2‖ ≤ V) :
    ‖physicalBlockMean a (realCovarianceError a K v A * B)‖ ≤
      (‖a‖^2*(1+V)*‖K‖^2)*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
  let T := Matrix.of (fun i j => K*A j i*K)
  let D := Matrix.diagonal (fun i => (v i-2) • (K*A i i*K))
  have hT := sqrt_physicalBlockEnergy_sandwich_transpose K A
  have hD := sqrt_physicalBlockEnergy_diagonal_sandwich K (fun i => v i-2) A V hV hv
  have ht : ‖physicalBlockMean a (T*B)‖ ≤
      ‖a‖*(‖K‖^2*Real.sqrt (physicalBlockEnergy A))*Real.sqrt (physicalBlockEnergy B) :=
    (norm_physicalBlockMean_mul_le a T B).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (norm_nonneg _)) (Real.sqrt_nonneg _))
  have hd : ‖physicalBlockMean a (D*B)‖ ≤
      ‖a‖*((V*‖K‖^2)*Real.sqrt (physicalBlockEnergy A))*Real.sqrt (physicalBlockEnergy B) :=
    (norm_physicalBlockMean_mul_le a D B).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) (Real.sqrt_nonneg _))
  change ‖physicalBlockMean a ((a • (T+D))*B)‖ ≤ _
  rw [smul_mul_assoc,physicalBlockMean_smul,norm_smul,add_mul,physicalBlockMean_add]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg a)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add ht hd) (norm_nonneg a)).trans_eq
  ring

/-- The complex covariance has only its actual diagonal variance correction. -/
theorem norm_complexCovarianceError_pair_le (a : ℂ) (K : R) (v : n → ℂ)
    (A B : Matrix n n R) (V : ℝ) (hV : 0 ≤ V) (hv : ∀ i, ‖v i-1‖ ≤ V) :
    ‖physicalBlockMean a (complexCovarianceError a K v A * B)‖ ≤
      (‖a‖^2*V*‖K‖^2)*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
  let D := Matrix.diagonal (fun i => (v i-1) • (K*A i i*K))
  have hD := sqrt_physicalBlockEnergy_diagonal_sandwich K (fun i => v i-1) A V hV hv
  change ‖physicalBlockMean a ((a • D)*B)‖ ≤ _
  rw [smul_mul_assoc,physicalBlockMean_smul,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_physicalBlockMean_mul_le a D B) (norm_nonneg a)).trans
  calc
    _ ≤ ‖a‖*(‖a‖*((V*‖K‖^2)*Real.sqrt (physicalBlockEnergy A))*Real.sqrt (physicalBlockEnergy B)) := by
      gcongr
    _ = _ := by ring

end CovarianceBounds

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
/-- The true variance map is bounded by its fixed coefficient norms. -/
theorem norm_varianceMap_le {k d : ℕ} (K : Fin k → InternalMatrix d) (U : InternalMatrix d) :
    ‖varianceMap K U‖ ≤ (∑ r, ‖K r‖^2)*‖U‖ := by
  change ‖∑ r, K r*U*K r‖ ≤ _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, ‖K r‖^2*‖U‖ := by
      apply Finset.sum_le_sum
      intro r _
      apply ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq
      ring
    _ = _ := by rw [Finset.sum_mul]

/-- The first three projected Dyson errors are linear in the two-resolvent
partial trace and in the ordinary one-resolvent local-law errors. The last
covariance source remains inside its exact scalar trace. -/
theorem projectedDysonError_scalar_bound {d : ℕ}
    (S : InternalMatrix d →ₗ[ℂ] InternalMatrix d) (C : ℝ) (_hC : 0 ≤ C)
    (hS : ∀ U, ‖S U‖ ≤ C*‖U‖)
    (J Ms Mt Gs Gt Y E₂ : InternalMatrix d) (z E : ℂ)
    (φ : InternalMatrix d →L[ℂ] ℂ) :
    ‖φ (projectedDysonError S J Ms Mt Gs Gt Y E₂ z E)‖ ≤
      ‖φ‖*(C*(‖Gs-Ms‖+‖Gt-Mt‖)+‖z-E‖*‖J‖)*‖Y‖ + ‖φ E₂‖ := by
  have h₁ : ‖S (Gs-Ms)*Y‖ ≤ C*‖Gs-Ms‖*‖Y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))
  have h₂ : ‖S Y*(Gt-Mt)‖ ≤ C*‖Y‖*‖Gt-Mt‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))
  have h₃ : ‖(z-E) • (J*Y)‖ ≤ ‖z-E‖*(‖J‖*‖Y‖) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
  unfold projectedDysonError
  rw [map_add]
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  apply (φ.le_opNorm _).trans
  apply (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₃) (norm_nonneg _)).trans_eq
  ring

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual covariance error is controlled uniformly by the two block
energies, with its true `N⁻²` normalization and diagonal variance profile. -/
theorem actualCovarianceError_pair_bound {d N : ℕ} (P : Pencil k d)
    (A B : Matrix (Fin N) (Fin N) (InternalMatrix d)) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    ‖physicalBlockMean (N : ℂ)⁻¹ (W.actualCovarianceError P N A*B)‖ ≤
      ((N : ℝ)⁻¹^2*(V+3)*(∑ r, ‖P.K r‖^2))*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
  let a := (N : ℂ)⁻¹
  let E := fun r => if β = .one then
    realCovarianceError a (P.K r) (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A
    else complexCovarianceError a (P.K r) (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A
  have hp (r : Fin k) (i : Fin N) : ‖(W.diagonalVarianceProfile N r i : ℂ)‖ ≤ V := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.diagonalVarianceProfile_nonneg N r i)]
    exact hv r i
  have hb (r : Fin k) : ‖physicalBlockMean a (E r*B)‖ ≤
      (‖a‖^2*(V+3)*‖P.K r‖^2)*
        (Real.sqrt (physicalBlockEnergy A)*Real.sqrt (physicalBlockEnergy B)) := by
    dsimp [E]
    split_ifs
    · have hh := norm_realCovarianceError_pair_le a (P.K r)
        (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A B (V+2) (by positivity)
        (fun i => (norm_sub_le _ _).trans (by simpa using add_le_add_right (hp r i) 2))
      simpa only [show (1 : ℝ)+(V+2)=V+3 by ring] using hh
    · apply (norm_complexCovarianceError_pair_le a (P.K r)
        (fun i => (W.diagonalVarianceProfile N r i : ℂ)) A B (V+1) (by positivity)
        (fun i => (norm_sub_le _ _).trans (by simpa using add_le_add_right (hp r i) 1))).trans
      gcongr
      linarith
  have he : W.actualCovarianceError P N A = ∑ r, E r := by
    unfold actualCovarianceError E
    split_ifs <;> rfl
  rw [he,Finset.sum_mul]
  have hm : physicalBlockMean a (∑ r, E r*B) = ∑ r, physicalBlockMean a (E r*B) := by
    simp only [physicalBlockMean,Matrix.trace_sum,Finset.smul_sum]
  change ‖physicalBlockMean a (∑ r, E r*B)‖ ≤ _
  rw [hm]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun r _ => hb r)).trans_eq
  simp only [Finset.sum_mul,Finset.mul_sum,a,norm_inv,Complex.norm_natCast]

/-- The complete covariance source in the actual projected identity contains
two such pairings; both symmetry classes and all diagonal corrections are kept. -/
theorem actualCovarianceSource_bound {d N : ℕ} (P : Pencil k d)
    (Gs Gt Y : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (φ : InternalMatrix d →L[ℂ] ℂ) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    ‖φ (physicalBlockMean (N : ℂ)⁻¹
      (W.actualCovarianceError P N Gs*Y+W.actualCovarianceError P N Y*Gt))‖ ≤
      (‖φ‖*((N : ℝ)⁻¹^2*(V+3)*(∑ r, ‖P.K r‖^2)))*Real.sqrt (physicalBlockEnergy Y)*
        (Real.sqrt (physicalBlockEnergy Gs)+Real.sqrt (physicalBlockEnergy Gt)) := by
  apply (φ.le_opNorm _).trans
  rw [physicalBlockMean_add]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg φ)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (W.actualCovarianceError_pair_bound P Gs Y V hV hv)
    (W.actualCovarianceError_pair_bound P Y Gt V hV hv)) (norm_nonneg φ)).trans_eq
  ring

/-- The source bound needed in (3.36), now for the actual evaluated pencil
and its actual covariance errors. No covariance error estimate is assumed. -/
theorem actual_projected_error_bound {d N : ℕ} (P : Pencil k d)
    (Gs Gt Y : Matrix (Fin N) (Fin N) (InternalMatrix d))
    (Ms Mt : InternalMatrix d) (z E : ℂ) (φ : InternalMatrix d →L[ℂ] ℂ)
    (V : ℝ) (hV : 0 ≤ V) (hv : ∀ r i, W.diagonalVarianceProfile N r i ≤ V) :
    let a := (N : ℂ)⁻¹
    let C := ∑ r, ‖P.K r‖^2
    ‖φ (projectedDysonError (varianceMap P.K) (distinguished d) Ms Mt
      (physicalBlockMean a Gs) (physicalBlockMean a Gt) (physicalBlockMean a Y)
      (physicalBlockMean a (W.actualCovarianceError P N Gs*Y+
        W.actualCovarianceError P N Y*Gt)) z E)‖ ≤
      ‖φ‖*(C*(‖physicalBlockMean a Gs-Ms‖+‖physicalBlockMean a Gt-Mt‖)+
        ‖z-E‖*‖distinguished d‖)*‖physicalBlockMean a Y‖ +
      (‖φ‖*((N : ℝ)⁻¹^2*(V+3)*C))*Real.sqrt (physicalBlockEnergy Y)*
        (Real.sqrt (physicalBlockEnergy Gs)+Real.sqrt (physicalBlockEnergy Gt)) := by
  dsimp only
  apply (projectedDysonError_scalar_bound (varianceMap P.K) (∑ r, ‖P.K r‖^2)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (norm_varianceMap_le P.K)
    (distinguished d) Ms Mt _ _ _ _ z E φ).trans
  exact add_le_add_left (W.actualCovarianceSource_bound P Gs Gt Y φ V hV hv) _

end WignerInput

end PolynomialWigner
