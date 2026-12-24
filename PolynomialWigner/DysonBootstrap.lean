import PolynomialWigner.ApproximateDysonEquation

/-! Deterministic stability bootstrap for the actual approximate Dyson
residual. This is a quantitative small-error implication, not a probabilistic
local-law hypothesis. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

/-- Multiplication for the fixed entrywise matrix norm costs only the fixed
internal dimension. -/
theorem internalMatrix_norm_mul_le (A B : InternalMatrix d) :
    ‖A*B‖ ≤ (d+1 : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ t, ‖A i t * B t j‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin (d+1), ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- Exact quadratic expansion of the Dyson residual around its physical
solution. Only the linear variance map and the two displayed equations are used. -/
theorem Pencil.stability_of_approximate_dyson (L : Pencil k d) (C M m E : InternalMatrix d)
    (hM : M * (C - L.variance M) = 1)
    (hm : (C - L.variance m) * m = 1 + E) :
    L.stability M M (m-M) = M*E + M*L.variance (m-M)*(m-M) := by
  have hS : L.variance m = L.variance M + L.variance (m-M) := by
    have hs := (varianceMap L.K).map_sub m M
    change L.variance (m-M) = L.variance m - L.variance M at hs
    rw [hs]
    abel
  have hh := congrArg (fun T => M*T) hm
  have hexp : M*((C-L.variance m)*m) = m - M*L.variance (m-M)*m := by
    calc
      _ = (M*(C-L.variance M))*m - M*L.variance (m-M)*m := by rw [hS]; noncomm_ring
      _ = _ := by rw [hM,one_mul]
  dsimp only at hh
  rw [hexp,mul_add,mul_one] at hh
  unfold Pencil.stability
  calc
    _ = (m - M*L.variance (m-M)*m - M) + M*L.variance (m-M)*(m-M) := by noncomm_ring
    _ = _ := by rw [hh]; noncomm_ring

/-- Stability yields a linear error term plus a controlled quadratic term. -/
theorem Pencil.approximate_dyson_norm_bound (L : Pencil k d) (C M m E : InternalMatrix d)
    (hM : M * (C - L.variance M) = 1)
    (hm : (C - L.variance m) * m = 1 + E)
    (s : ℝ) (hs : 0 ≤ s) (hStable : StableWithBound (L.stability M M) s) :
    ‖m-M‖ ≤ s * (d+1 : ℝ) * ‖M‖ * ‖E‖ +
      s * (d+1 : ℝ) ^ 2 * ‖M‖ * ‖L.varianceCLM‖ * ‖m-M‖ ^ 2 := by
  calc
    _ ≤ s * ‖L.stability M M (m-M)‖ := hStable.norm_le _
    _ = s * ‖M*E + M*L.variance (m-M)*(m-M)‖ := by rw [L.stability_of_approximate_dyson C M m E hM hm]
    _ ≤ s * (‖M*E‖ + ‖M*L.variance (m-M)*(m-M)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    _ ≤ s * ((d+1 : ℝ)*‖M‖*‖E‖ +
        (d+1 : ℝ) * ((d+1 : ℝ)*‖M‖*(‖L.varianceCLM‖*‖m-M‖)) * ‖m-M‖) := by
      apply mul_le_mul_of_nonneg_left _ hs
      apply add_le_add (internalMatrix_norm_mul_le M E)
      apply (internalMatrix_norm_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (internalMatrix_norm_mul_le _ _).trans
      exact mul_le_mul_of_nonneg_left (L.varianceCLM.le_opNorm _) (by positivity)
    _ = _ := by ring

/-- The deterministic bootstrap absorption: if the current error is inside
the stability radius, the residual controls it linearly. -/
theorem Pencil.approximate_dyson_small_error_bound (L : Pencil k d) (C M m E : InternalMatrix d)
    (hM : M * (C - L.variance M) = 1)
    (hm : (C - L.variance m) * m = 1 + E)
    (s : ℝ) (hs : 0 ≤ s) (hStable : StableWithBound (L.stability M M) s)
    (hsmall : (s * (d+1 : ℝ) ^ 2 * ‖M‖ * ‖L.varianceCLM‖) * ‖m-M‖ ≤ 1/2) :
    ‖m-M‖ ≤ 2 * s * (d+1 : ℝ) * ‖M‖ * ‖E‖ := by
  have h := L.approximate_dyson_norm_bound C M m E hM hm s hs hStable
  have hh := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (m-M))
  nlinarith

/-- Applying the stability bootstrap to the actual averaged generalized
resolvent displays the remaining averaged-source estimate explicitly. -/
theorem Pencil.actual_resolventMean_small_error_bound (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (D : DysonData L)
    {N : ℕ} (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (s : ℝ) (hs : 0 ≤ s) (hStable : StableWithBound (L.stability (D.M z) (D.M z)) s)
    (hsmall : (s * (d+1 : ℝ) ^ 2 * ‖D.M z‖ * ‖L.varianceCLM‖) *
      ‖L.resolventMean z X - D.M z‖ ≤ 1/2) :
    ‖L.resolventMean z X - D.M z‖ ≤ 2 * s * (d+1 : ℝ) * ‖D.M z‖ *
      ‖(((N+1 : ℕ) : ℂ)⁻¹) • ∑ i, L.schurDysonError z X i * L.physicalResolvent z X i i‖ := by
  apply L.approximate_dyson_small_error_bound (L.constant z) (D.M z) (L.resolventMean z X) _
    _ (L.actual_averaged_approximate_dyson hL z hz X hX) s hs hStable hsmall
  rw [← D.dyson z hz]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))

end PolynomialWigner
