import PolynomialWigner.DysonBootstrap
import PolynomialWigner.EntryCovariance

/-! The constant-profile stability inverse and the diagonal-variance
perturbation in Lemma 3.2. All inverse formulas and dimension dependence are
proved directly; no matrix Dyson equation for the perturbed profile is assumed. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- Normalized mean of a vector of internal blocks. -/
def blockVectorMean (R : Fin (N+1) → InternalMatrix d) : InternalMatrix d :=
  (((N+1 : ℕ) : ℂ)⁻¹) • ∑ i, R i

theorem blockVectorMean_const (A : InternalMatrix d) :
    blockVectorMean (fun _ : Fin (N+1) => A) = A := by
  unfold blockVectorMean
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero N),one_smul]

theorem blockVectorMean_add (R T : Fin (N+1) → InternalMatrix d) :
    blockVectorMean (R+T) = blockVectorMean R + blockVectorMean T := by
  simp [blockVectorMean,Finset.sum_add_distrib,smul_add]

theorem blockVectorMean_sub (R T : Fin (N+1) → InternalMatrix d) :
    blockVectorMean (R-T) = blockVectorMean R - blockVectorMean T := by
  simp [blockVectorMean,Finset.sum_sub_distrib,smul_sub]

theorem norm_blockVectorMean_le (R : Fin (N+1) → InternalMatrix d) :
    ‖blockVectorMean R‖ ≤ ‖R‖ := by
  have hn : (0 : ℝ) < (N+1 : ℕ) := by positivity
  calc
    _ = (((N+1 : ℕ) : ℝ)⁻¹) * ‖∑ i, R i‖ := by
      rw [blockVectorMean,norm_smul,norm_inv,Complex.norm_natCast]
    _ ≤ (((N+1 : ℕ) : ℝ)⁻¹) * ∑ i, ‖R i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (((N+1 : ℕ) : ℝ)⁻¹) * ∑ _i : Fin (N+1), ‖R‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      exact Finset.sum_le_sum (fun i _ => norm_le_pi_norm R i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];
                rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

/-- Linearization at a constant block vector. -/
def Pencil.constantProfileStability (L : Pencil k d) (M : InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) : Fin (N+1) → InternalMatrix d :=
  fun i => R i - M * L.variance (blockVectorMean R) * M

theorem Pencil.blockVectorMean_constantProfileStability (L : Pencil k d) (M : InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) :
    blockVectorMean (L.constantProfileStability M R) = L.stability M M (blockVectorMean R) := by
  change blockVectorMean (R - fun _ => M*L.variance (blockVectorMean R)*M) = _
  rw [blockVectorMean_sub,blockVectorMean_const]
  rfl

/-- Formula (3.7): retain the mean-zero component and invert only the block mean. -/
def constantProfileInverse (Q : InternalMatrix d → InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) : Fin (N+1) → InternalMatrix d :=
  fun i => R i - blockVectorMean R + Q (blockVectorMean R)

theorem blockVectorMean_constantProfileInverse (Q : InternalMatrix d → InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) :
    blockVectorMean (constantProfileInverse Q R) = Q (blockVectorMean R) := by
  change blockVectorMean ((R - fun _ => blockVectorMean R) + fun _ => Q (blockVectorMean R)) = _
  rw [blockVectorMean_add,blockVectorMean_sub,blockVectorMean_const,blockVectorMean_const]
  abel

theorem Pencil.constantProfileInverse_left (L : Pencil k d) (M : InternalMatrix d)
    (Q : InternalMatrix d → InternalMatrix d)
    (hQ : ∀ A, Q (L.stability M M A) = A) (R : Fin (N+1) → InternalMatrix d) :
    constantProfileInverse Q (L.constantProfileStability M R) = R := by
  funext i
  change L.constantProfileStability M R i - blockVectorMean (L.constantProfileStability M R) +
    Q (blockVectorMean (L.constantProfileStability M R)) = R i
  rw [L.blockVectorMean_constantProfileStability,hQ]
  unfold Pencil.constantProfileStability Pencil.stability
  abel

theorem Pencil.constantProfileInverse_right (L : Pencil k d) (M : InternalMatrix d)
    (Q : InternalMatrix d → InternalMatrix d)
    (hQ : ∀ A, L.stability M M (Q A) = A) (R : Fin (N+1) → InternalMatrix d) :
    L.constantProfileStability M (constantProfileInverse Q R) = R := by
  funext i
  simp only [Pencil.constantProfileStability,blockVectorMean_constantProfileInverse,
    constantProfileInverse]
  have h := hQ (blockVectorMean R)
  unfold Pencil.stability at h
  rw [show R i - blockVectorMean R + Q (blockVectorMean R) -
      M*L.variance (Q (blockVectorMean R))*M =
      R i - blockVectorMean R + (Q (blockVectorMean R) - M*L.variance (Q (blockVectorMean R))*M) by abel]
  rw [h]
  abel

theorem norm_constantProfileInverse_le (Q : InternalMatrix d → InternalMatrix d)
    (C : ℝ) (hC : 0 ≤ C) (hQ : ∀ A, ‖Q A‖ ≤ C * ‖A‖)
    (R : Fin (N+1) → InternalMatrix d) :
    ‖constantProfileInverse Q R‖ ≤ (2+C) * ‖R‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ‖R i‖ + ‖blockVectorMean R‖ + ‖Q (blockVectorMean R)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
    _ ≤ ‖R‖ + ‖R‖ + C*‖R‖ :=
      add_le_add (add_le_add (norm_le_pi_norm R i) (norm_blockVectorMean_le R))
        ((hQ _).trans (mul_le_mul_of_nonneg_left (norm_blockVectorMean_le R) hC))
    _ = _ := by ring

/-- The inverse of the constant-profile stability operator is bounded uniformly
in the number of physical blocks. -/
theorem Pencil.constantProfileStability_bounded_inverse (L : Pencil k d) (M : InternalMatrix d)
    (C : ℝ) (hC : 0 ≤ C) (hStable : StableWithBound (L.stability M M) C) :
    ∃ Q : (Fin (N+1) → InternalMatrix d) → (Fin (N+1) → InternalMatrix d),
      (∀ R, Q (L.constantProfileStability M R) = R) ∧
      (∀ R, L.constantProfileStability M (Q R) = R) ∧
      (∀ R, ‖Q R‖ ≤ (2+C)*‖R‖) := by
  obtain ⟨Q,hQL,hQR,hQnorm⟩ := hStable
  exact ⟨constantProfileInverse Q,L.constantProfileInverse_left M Q hQL,
    L.constantProfileInverse_right M Q hQR,norm_constantProfileInverse_le Q C hC hQnorm⟩

/-- The corresponding lower bound is uniform in the physical dimension. -/
theorem Pencil.constantProfileStability_norm_lower_bound (L : Pencil k d) (M : InternalMatrix d)
    (C : ℝ) (hC : 0 ≤ C) (hStable : StableWithBound (L.stability M M) C)
    (R : Fin (N+1) → InternalMatrix d) :
    ‖R‖ ≤ (2+C) * ‖L.constantProfileStability M R‖ := by
  obtain ⟨Q,hleft,_,hbound⟩ := L.constantProfileStability_bounded_inverse (N := N) M C hC hStable
  simpa only [hleft] using hbound (L.constantProfileStability M R)

/-- The diagonal variance correction, using the full dimension in the denominator. -/
def Pencil.diagonalProfileCorrection (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (R : Fin (N+1) → InternalMatrix d) :
    Fin (N+1) → InternalMatrix d :=
  fun i => (((N+1 : ℕ) : ℂ)⁻¹) • ∑ r, ((v r i - 1 : ℝ) : ℂ) • (L.K r * R i * L.K r)

/-- Actual vector covariance map in Lemma 3.2. -/
def Pencil.profileVariance (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (R : Fin (N+1) → InternalMatrix d) : Fin (N+1) → InternalMatrix d :=
  fun i => L.variance (blockVectorMean R) + L.diagonalProfileCorrection v R i

/-- The diagonal profile differs from the constant covariance by O(1/N),
with an explicit dimension-independent coefficient. -/
theorem Pencil.diagonalProfileCorrection_norm_le (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hv : ∀ r i, |v r i - 1| ≤ V) (R : Fin (N+1) → InternalMatrix d) :
    ‖L.diagonalProfileCorrection v R‖ ≤
      (((N+1 : ℕ) : ℝ)⁻¹) * V * (d+1 : ℝ)^2 * (∑ r, ‖L.K r‖^2) * ‖R‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(((N+1 : ℕ) : ℂ)⁻¹) • ∑ r, ((v r i-1 : ℝ) : ℂ) • (L.K r*R i*L.K r)‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (((N+1 : ℕ) : ℝ)⁻¹) * ∑ r, ‖((v r i-1 : ℝ) : ℂ) • (L.K r*R i*L.K r)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (((N+1 : ℕ) : ℝ)⁻¹) * ∑ r, V * (d+1 : ℝ)^2 * ‖L.K r‖^2 * ‖R‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_mul (hv r i) (internalMatrix_norm_mul_le _ _) (norm_nonneg _) hV).trans
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)) hV).trans
      calc
        _ = V*(d+1 : ℝ)^2*‖L.K r‖^2*‖R i‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm R i) (by positivity)
    _ = _ := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Specialization to the actual Wigner diagonal-variance profile; the bound
comes from its original variance hypothesis. -/
theorem WignerInput.actual_diagonalProfileCorrection_bound
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ) (L : Pencil k d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (R : Fin (N+1) → InternalMatrix d),
      ‖L.diagonalProfileCorrection (W.diagonalVarianceProfile (N+1)) R‖ ≤
        (((N+1 : ℕ) : ℝ)⁻¹) * C * ‖R‖ := by
  obtain ⟨V,hV,hv⟩ := W.diagonalVarianceProfile_uniform_bound
  refine ⟨(V+1)*(d+1 : ℝ)^2*(∑ r, ‖L.K r‖^2),by positivity,?_⟩
  intro N R
  have hprofile : ∀ r i, |W.diagonalVarianceProfile (N+1) r i - 1| ≤ V+1 := by
    intro r i
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (W.diagonalVarianceProfile_nonneg _ _ _),abs_one]
    exact add_le_add_right (hv _ (Nat.succ_pos _) r i) _
  simpa only [mul_assoc] using L.diagonalProfileCorrection_norm_le
    (W.diagonalVarianceProfile (N+1)) (V+1) (by positivity) hprofile R

end PolynomialWigner
