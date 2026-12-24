import PolynomialWigner.ProfileStabilityPerturbation

/-! The actual vector-profile Jacobian remains invertible at a nonconstant
solution close to the constant physical branch. The inverse is constructed by
finite-dimensional perturbation, with an explicit uniform norm bound. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}
set_option maxHeartbeats 1000000

def Pencil.variableProfileStability (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (R H : Fin (N+1) → InternalMatrix d) : Fin (N+1) → InternalMatrix d :=
  fun i=>H i-R i*L.profileVariance v H i*R i

def Pencil.variableProfileStabilityLM (L : Pencil k d) (v : Fin k → Fin (N+1) → ℝ)
    (R : Fin (N+1) → InternalMatrix d) :
    (Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d) where
  toFun := L.variableProfileStability v R
  map_add' H T := by
    funext i
    have hS := (varianceMap L.K).map_add (blockVectorMean H) (blockVectorMean T)
    change L.variance (blockVectorMean H+blockVectorMean T)=L.variance (blockVectorMean H)+L.variance (blockVectorMean T) at hS
    simp only [Pencil.variableProfileStability,Pencil.profileVariance,blockVectorMean_add,hS,
      L.diagonalProfileCorrection_add,Pi.add_apply]
    noncomm_ring
  map_smul' c H := by
    funext i
    have hmean : blockVectorMean (c • H)=c • blockVectorMean H := by
      simp [blockVectorMean,Finset.smul_sum,smul_smul,mul_comm]
    have hS := (varianceMap L.K).map_smul c (blockVectorMean H)
    change L.variance (c • blockVectorMean H)=c • L.variance (blockVectorMean H) at hS
    simp only [Pencil.variableProfileStability,Pencil.profileVariance,hmean,hS,
      L.diagonalProfileCorrection_smul,Pi.smul_apply,RingHom.id_apply,
      smul_sub]
    rw [← smul_add,mul_smul_comm,smul_mul_assoc]

theorem Pencil.variableProfileStability_difference_norm_le (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) (m r S₀ : ℝ)
    (hm : 0≤m) (hr : 0≤r) (hS : 0≤S₀)
    (hM : ‖M‖≤m) (hR : ‖R-(fun _=>M)‖≤r)
    (hSnorm : ∀H,‖L.profileVariance v H‖≤S₀*‖H‖)
    (H : Fin (N+1) → InternalMatrix d) :
    ‖L.profileStability v M H-L.variableProfileStability v R H‖≤
      ((d+1:ℝ)^2*S₀*r*(2*m+r))*‖H‖ := by
  have hdiff (i:Fin (N+1)) : ‖R i-M‖≤r := (norm_le_pi_norm (R-(fun _=>M)) i).trans hR
  have hRi (i:Fin (N+1)) : ‖R i‖≤m+r := by
    have ht : ‖R i‖≤‖R i-M‖+‖M‖ := by
      simpa only [sub_add_cancel] using norm_add_le (R i-M) M
    linarith [hdiff i]
  have hSi (i:Fin (N+1)) : ‖L.profileVariance v H i‖≤S₀*‖H‖ :=
    (norm_le_pi_norm _ i).trans (hSnorm H)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(H i-M*L.profileVariance v H i*M)-(H i-R i*L.profileVariance v H i*R i)‖≤_
  rw [show (H i-M*L.profileVariance v H i*M)-(H i-R i*L.profileVariance v H i*R i)=
    (R i-M)*L.profileVariance v H i*R i+M*L.profileVariance v H i*(R i-M) by noncomm_ring]
  calc
    _ ≤ ‖(R i-M)*L.profileVariance v H i*R i‖+‖M*L.profileVariance v H i*(R i-M)‖ := norm_add_le _ _
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖R i-M‖*‖L.profileVariance v H i‖)*‖R i‖+
      (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.profileVariance v H i‖)*‖R i-M‖ := by
      apply add_le_add
      · exact (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
      · exact (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*r*(S₀*‖H‖))*(m+r)+
      (d+1:ℝ)*((d+1:ℝ)*m*(S₀*‖H‖))*r := by
      gcongr <;> first | exact hdiff i | exact hSi i | exact hRi i | exact hM
    _ = _ := by ring

/-- A true two-sided stability inverse at the variable profile. The threshold
and inverse bound depend only on the displayed deterministic norm controls. -/
theorem Pencil.variableProfileStability_bounded_inverse (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d) (C₀ m r S₀ : ℝ)
    (hC : 0≤C₀) (hm : 0≤m) (hr : 0≤r) (hS : 0≤S₀)
    (hM : ‖M‖≤m) (hR : ‖R-(fun _=>M)‖≤r)
    (hSnorm : ∀H,‖L.profileVariance v H‖≤S₀*‖H‖)
    (hbase : ∀H,‖H‖≤C₀*‖L.profileStability v M H‖)
    (hsmall : C₀*((d+1:ℝ)^2*S₀*r*(2*m+r))≤1/2) :
    ∃Q:(Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d),
      (∀H,Q (L.variableProfileStability v R H)=H) ∧
      (∀H,L.variableProfileStability v R (Q H)=H) ∧
      (∀H,‖Q H‖≤(2*C₀)*‖H‖) := by
  exact finiteDimensional_bounded_inverse_of_perturbation (L.profileStabilityLM v M)
    (L.variableProfileStabilityLM v R) C₀ ((d+1:ℝ)^2*S₀*r*(2*m+r)) hC (by positivity)
    hbase (L.variableProfileStability_difference_norm_le v M R m r S₀ hm hr hS hM hR hSnorm) hsmall

/-- Convenient inverse-to-inverse form for a constructed perturbed profile. -/
theorem Pencil.variableProfileStability_bounded_inverse_of_inverse (L : Pencil k d)
    (v : Fin k → Fin (N+1) → ℝ) (M : InternalMatrix d)
    (R : Fin (N+1) → InternalMatrix d)
    (Q₀:(Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d))
    (C₀ m r S₀ : ℝ) (hC : 0≤C₀) (hm : 0≤m) (hr : 0≤r) (hS : 0≤S₀)
    (hM : ‖M‖≤m) (hR : ‖R-(fun _=>M)‖≤r)
    (hSnorm : ∀H,‖L.profileVariance v H‖≤S₀*‖H‖)
    (hleft : ∀H,Q₀ (L.profileStability v M H)=H)
    (hQ : ∀H,‖Q₀ H‖≤C₀*‖H‖)
    (hsmall : C₀*((d+1:ℝ)^2*S₀*r*(2*m+r))≤1/2) :
    ∃Q:(Fin (N+1) → InternalMatrix d) →ₗ[ℂ] (Fin (N+1) → InternalMatrix d),
      (∀H,Q (L.variableProfileStability v R H)=H) ∧
      (∀H,L.variableProfileStability v R (Q H)=H) ∧
      (∀H,‖Q H‖≤(2*C₀)*‖H‖) := by
  apply L.variableProfileStability_bounded_inverse v M R C₀ m r S₀ hC hm hr hS hM hR hSnorm ?_ hsmall
  intro H
  simpa only [hleft] using hQ (L.profileStability v M H)

end PolynomialWigner
