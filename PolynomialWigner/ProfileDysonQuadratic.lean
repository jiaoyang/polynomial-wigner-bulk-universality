import PolynomialWigner.ProfileStabilityPerturbation
import PolynomialWigner.QuadraticFixedPoint

/-! The exact affine and quadratic Dyson remainder for the actual variance
profile. The estimates use the maximum block norm uniformly in block count. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem blockVectorMean_smul (c : ℂ) (R : Fin (N+1)→InternalMatrix d) :
    blockVectorMean (c • R)=c • blockVectorMean R := by
  simp [blockVectorMean,Finset.smul_sum,smul_smul,mul_comm]

 def Pencil.profileVarianceLM (L : Pencil k d) (v : Fin k→Fin (N+1)→ℝ) :
    (Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d) where
  toFun := L.profileVariance v
  map_add' R T := by
    funext i
    have hS := (varianceMap L.K).map_add (blockVectorMean R) (blockVectorMean T)
    change L.variance (blockVectorMean R+blockVectorMean T)=
      L.variance (blockVectorMean R)+L.variance (blockVectorMean T) at hS
    simp only [Pencil.profileVariance,blockVectorMean_add,hS,
      L.diagonalProfileCorrection_add,Pi.add_apply]
    abel
  map_smul' c R := by
    funext i
    have hS := (varianceMap L.K).map_smul c (blockVectorMean R)
    change L.variance (c • blockVectorMean R)=c • L.variance (blockVectorMean R) at hS
    simp only [Pencil.profileVariance,blockVectorMean_smul,hS,
      L.diagonalProfileCorrection_smul,Pi.smul_apply,smul_add,RingHom.id_apply]

 @[simp] theorem Pencil.profileVarianceLM_apply (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (R : Fin (N+1)→InternalMatrix d) :
    L.profileVarianceLM v R=L.profileVariance v R := rfl

 theorem Pencil.profileVariance_norm_le (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hcor : ∀R,‖L.diagonalProfileCorrection v R‖≤δ*‖R‖)
    (R : Fin (N+1)→InternalMatrix d) :
    ‖L.profileVariance v R‖≤(‖L.varianceCLM‖+δ)*‖R‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ‖L.variance (blockVectorMean R)‖+‖L.diagonalProfileCorrection v R i‖ := norm_add_le _ _
    _ ≤ ‖L.varianceCLM‖*‖R‖+δ*‖R‖ := add_le_add
      ((L.varianceCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (norm_blockVectorMean_le R) (norm_nonneg _)))
      ((norm_le_pi_norm _ i).trans (hcor R))
    _ = _ := by ring

 def Pencil.profileDysonForce (L : Pencil k d) (v : Fin k→Fin (N+1)→ℝ)
    (M : InternalMatrix d) : Fin (N+1)→InternalMatrix d :=
  fun i=>M*L.diagonalProfileCorrection v (fun _=>M) i*M

 def Pencil.profileDysonLinear (L : Pencil k d) (v : Fin k→Fin (N+1)→ℝ)
    (M : InternalMatrix d) : (Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d) where
  toFun R := fun i=>M*L.diagonalProfileCorrection v (fun _=>M) i*R i
  map_add' R T := by ext i a b; simp [mul_add]
  map_smul' c R := by ext i a b; simp [mul_smul_comm]

 def Pencil.profileDysonBilinear (L : Pencil k d) (v : Fin k→Fin (N+1)→ℝ)
    (M : InternalMatrix d) :
    (Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d) where
  toFun R := {
    toFun T := fun i=>M*L.profileVariance v R i*T i
    map_add' T U := by ext i a b; simp [mul_add]
    map_smul' c T := by ext i a b; simp [mul_smul_comm] }
  map_add' R T := by
    apply LinearMap.ext
    intro U
    funext i
    have h := congrFun ((L.profileVarianceLM v).map_add R T) i
    simp only [Pencil.profileVarianceLM_apply,Pi.add_apply] at h
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,h]
    noncomm_ring
  map_smul' c R := by
    apply LinearMap.ext
    intro U
    funext i
    have h := congrFun ((L.profileVarianceLM v).map_smul c R) i
    simp only [Pencil.profileVarianceLM_apply,Pi.smul_apply,RingHom.id_apply] at h
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,h,
      mul_smul_comm,smul_mul_assoc,RingHom.id_apply]

 theorem Pencil.profileDysonForce_norm_le (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (M : InternalMatrix d) {m δ : ℝ}
    (hm : 0≤m) (hδ : 0≤δ) (hM : ‖M‖≤m)
    (hcor : ∀R,‖L.diagonalProfileCorrection v R‖≤δ*‖R‖) :
    ‖L.profileDysonForce v M‖≤(d+1:ℝ)^2*m^3*δ := by
  have hc (i : Fin (N+1)) : ‖L.diagonalProfileCorrection v (fun _=>M) i‖≤δ*m := by
    apply (norm_le_pi_norm _ i).trans ((hcor _).trans _)
    apply mul_le_mul_of_nonneg_left _ hδ
    exact (pi_norm_le_iff_of_nonneg hm).mpr (fun _=>hM)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.diagonalProfileCorrection v (fun _=>M) i‖)*‖M‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*m*(δ*m))*m := by gcongr; exact hc i
    _ = _ := by ring

 theorem Pencil.profileDysonLinear_norm_le (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (M : InternalMatrix d) {m δ : ℝ}
    (hm : 0≤m) (hδ : 0≤δ) (hM : ‖M‖≤m)
    (hcor : ∀R,‖L.diagonalProfileCorrection v R‖≤δ*‖R‖)
    (R : Fin (N+1)→InternalMatrix d) :
    ‖L.profileDysonLinear v M R‖≤((d+1:ℝ)^2*m^2*δ)*‖R‖ := by
  have hc (i : Fin (N+1)) : ‖L.diagonalProfileCorrection v (fun _=>M) i‖≤δ*m := by
    apply (norm_le_pi_norm _ i).trans ((hcor _).trans _)
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hm).mpr (fun _=>hM)) hδ
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖M*L.diagonalProfileCorrection v (fun _=>M) i*R i‖≤_
  calc
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.diagonalProfileCorrection v (fun _=>M) i‖)*‖R i‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*m*(δ*m))*‖R‖ := by
      gcongr
      · exact hc i
      · exact norm_le_pi_norm R i
    _ = _ := by ring

 theorem Pencil.profileDysonBilinear_norm_le (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (M : InternalMatrix d) {m δ : ℝ}
    (hm : 0≤m) (hδ : 0≤δ) (hM : ‖M‖≤m)
    (hcor : ∀R,‖L.diagonalProfileCorrection v R‖≤δ*‖R‖)
    (R T : Fin (N+1)→InternalMatrix d) :
    ‖L.profileDysonBilinear v M R T‖≤
      ((d+1:ℝ)^2*m*(‖L.varianceCLM‖+δ))*‖R‖*‖T‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖M*L.profileVariance v R i*T i‖≤_
  calc
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.profileVariance v R i‖)*‖T i‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*m*((‖L.varianceCLM‖+δ)*‖R‖))*‖T‖ := by
      gcongr
      · exact (norm_le_pi_norm _ i).trans (L.profileVariance_norm_le v hδ hcor R)
      · exact norm_le_pi_norm T i
    _ = _ := by ring

end PolynomialWigner
