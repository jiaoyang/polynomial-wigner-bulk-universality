import PolynomialWigner.ProfileDysonExistence
import PolynomialWigner.PerturbedProfileStability

/-! Quantitative uniqueness and parameter continuity of the near-constant
profile Dyson solution. The comparison uses its actual equations and the
uniform constant-profile stability inverse. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}
set_option maxHeartbeats 1800000

lemma Pencil.profile_dyson_difference (L : Pencil k d)
    (v w : Fin k→Fin (N+1)→ℝ) (A : InternalMatrix d)
    (R T : Fin (N+1)→InternalMatrix d)
    (hR : ∀i,(A-L.profileVariance v R i)*R i=1)
    (hT : ∀i,(A-L.profileVariance w T i)*T i=1) (i : Fin (N+1)) :
    R i-T i=R i*(L.profileVariance v (R-T) i+
      (L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i))*T i := by
  have hRl : R i*(A-L.profileVariance v R i)=1 := Matrix.mul_eq_one_comm.mp (hR i)
  have hd := congrFun ((L.profileVarianceLM v).map_sub R T) i
  change L.profileVariance v (R-T) i=L.profileVariance v R i-L.profileVariance v T i at hd
  have he : L.profileVariance v (R-T) i+
      (L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i) =
      (A-L.profileVariance w T i)-(A-L.profileVariance v R i) := by
    rw [hd]
    unfold Pencil.profileVariance
    abel
  rw [he,mul_sub,sub_mul,mul_assoc, hT i,mul_one, hRl,one_mul]

/-- Stability controls the difference of two nearby genuine nonlinear
solutions by the difference of their variance profiles. -/
theorem Pencil.profile_dyson_comparison (L : Pencil k d)
    (v w : Fin k→Fin (N+1)→ℝ) (A M : InternalMatrix d)
    (R T : Fin (N+1)→InternalMatrix d)
    {C m r δ ε : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hδ : 0≤δ) (hε : 0≤ε)
    (hM : ‖M‖≤m) (hStable : StableWithBound (L.stability M M) C)
    (hRnear : ‖R-(fun _=>M)‖≤r) (hTnear : ‖T-(fun _=>M)‖≤r)
    (hR : ∀i,(A-L.profileVariance v R i)*R i=1)
    (hT : ∀i,(A-L.profileVariance w T i)*T i=1)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hdiff : ∀H,‖L.diagonalProfileCorrection v H-L.diagonalProfileCorrection w H‖≤ε*‖H‖)
    (hsmall : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2) :
    ‖R-T‖≤2*(2+C)*(d+1:ℝ)^2*(m+r)^3*ε := by
  let H := R-T
  have hRi (i:Fin (N+1)) : ‖R i-M‖≤r := (norm_le_pi_norm (R-(fun _=>M)) i).trans hRnear
  have hTi (i:Fin (N+1)) : ‖T i-M‖≤r := (norm_le_pi_norm (T-(fun _=>M)) i).trans hTnear
  have hRn (i:Fin (N+1)) : ‖R i‖≤m+r := by
    have h := norm_add_le (R i-M) M
    rw [sub_add_cancel] at h
    linarith [hRi i]
  have hTn (i:Fin (N+1)) : ‖T i‖≤m+r := by
    have h := norm_add_le (T i-M) M
    rw [sub_add_cancel] at h
    linarith [hTi i]
  have hTnorm : ‖T‖≤m+r := (pi_norm_le_iff_of_nonneg (add_nonneg hm hr)).mpr hTn
  have hS : ‖L.variance (blockVectorMean H)‖≤‖L.varianceCLM‖*‖H‖ :=
    (L.varianceCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_blockVectorMean_le H) (norm_nonneg _))
  have hcorH (i:Fin (N+1)) : ‖L.diagonalProfileCorrection v H i‖≤δ*‖H‖ :=
    (norm_le_pi_norm _ i).trans (hcor H)
  have hcorT (i:Fin (N+1)) : ‖L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i‖≤ε*(m+r) :=
    (norm_le_pi_norm (L.diagonalProfileCorrection v T-L.diagonalProfileCorrection w T) i).trans
      ((hdiff T).trans (mul_le_mul_of_nonneg_left hTnorm hε))
  have he (i:Fin (N+1)) : L.constantProfileStability M H i =
      (R i-M)*L.variance (blockVectorMean H)*T i+
      M*L.variance (blockVectorMean H)*(T i-M)+
      R i*L.diagonalProfileCorrection v H i*T i+
      R i*(L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i)*T i := by
    have hd := L.profile_dyson_difference v w A R T hR hT i
    change H i=R i*(L.variance (blockVectorMean H)+L.diagonalProfileCorrection v H i+
      (L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i))*T i at hd
    change H i-M*L.variance (blockVectorMean H)*M=_
    rw [hd]
    noncomm_ring
  have htriple (U V W : InternalMatrix d) : ‖U*V*W‖≤(d+1:ℝ)^2*‖U‖*‖V‖*‖W‖ := by
    apply (internalMatrix_norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans_eq
    ring
  have hpoint (i:Fin (N+1)) : ‖L.constantProfileStability M H i‖≤
      (d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)*‖H‖+
        (d+1:ℝ)^2*(m+r)^3*ε := by
    rw [he]
    calc
      _ ≤ ((‖(R i-M)*L.variance (blockVectorMean H)*T i‖+
          ‖M*L.variance (blockVectorMean H)*(T i-M)‖)+
          ‖R i*L.diagonalProfileCorrection v H i*T i‖)+
          ‖R i*(L.diagonalProfileCorrection v T i-L.diagonalProfileCorrection w T i)*T i‖ :=
        (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) _)
      _ ≤ ((d+1:ℝ)^2*r*(‖L.varianceCLM‖*‖H‖)*(m+r)+
          (d+1:ℝ)^2*m*(‖L.varianceCLM‖*‖H‖)*r)+
          (d+1:ℝ)^2*(m+r)*(δ*‖H‖)*(m+r)+
          (d+1:ℝ)^2*(m+r)*(ε*(m+r))*(m+r) := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRi i | exact hS | exact hTn i)
            · exact (htriple _ _ _).trans (by gcongr <;> first | exact hM | exact hS | exact hTi i)
          · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRn i | exact hcorH i | exact hTn i)
        · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRn i | exact hcorT i | exact hTn i)
      _ = _ := by ring
  have hnorm : ‖L.constantProfileStability M H‖≤
      (d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)*‖H‖+
        (d+1:ℝ)^2*(m+r)^3*ε := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hpoint
  have hb := (L.constantProfileStability_norm_lower_bound M C hC hStable H).trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤2+C))
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg H)
  change ‖H‖≤_
  nlinarith

/-- Convex interpolation from unit diagonal variance to a supplied profile. -/
def varianceProfilePath (v : Fin k→Fin (N+1)→ℝ) (t : ℝ) : Fin k→Fin (N+1)→ℝ :=
  fun r i=>1+t*(v r i-1)

@[simp] lemma varianceProfilePath_zero (v : Fin k→Fin (N+1)→ℝ) :
    varianceProfilePath v 0=fun _ _=>1 := by funext r i; simp [varianceProfilePath]
@[simp] lemma varianceProfilePath_one (v : Fin k→Fin (N+1)→ℝ) :
    varianceProfilePath v 1=v := by funext r i; simp [varianceProfilePath]

lemma varianceProfilePath_nonneg (v : Fin k→Fin (N+1)→ℝ)
    (hv : ∀r i,0≤v r i) {t : ℝ} (ht : t∈Icc 0 1) (r : Fin k) (i : Fin (N+1)) :
    0≤varianceProfilePath v t r i := by
  dsimp [varianceProfilePath]
  nlinarith [ht.1,ht.2,mul_nonneg ht.1 (hv r i)]

lemma Pencil.diagonalProfileCorrection_path (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (t : ℝ) (H : Fin (N+1)→InternalMatrix d) :
    L.diagonalProfileCorrection (varianceProfilePath v t) H=(t:ℂ) • L.diagonalProfileCorrection v H := by
  funext i
  simp only [Pencil.diagonalProfileCorrection,varianceProfilePath,Pi.smul_apply,
    add_sub_cancel_left,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  rw [show (∑r:Fin k,((t:ℂ)*((v r i:ℂ)-1)) • (L.K r*H i*L.K r)) =
      (t:ℂ) • ∑r:Fin k,((v r i:ℂ)-1) • (L.K r*H i*L.K r) by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun r _=>mul_smul _ _ _)]
  rw [smul_smul,smul_smul,mul_comm]

lemma Pencil.diagonalProfileCorrection_path_bound (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) {δ : ℝ} (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    {t : ℝ} (ht : t∈Icc 0 1) (H : Fin (N+1)→InternalMatrix d) :
    ‖L.diagonalProfileCorrection (varianceProfilePath v t) H‖≤δ*‖H‖ := by
  rw [L.diagonalProfileCorrection_path,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hcor H)

lemma Pencil.diagonalProfileCorrection_path_difference (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) {δ : ℝ} (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (t s : ℝ) (H : Fin (N+1)→InternalMatrix d) :
    ‖L.diagonalProfileCorrection (varianceProfilePath v t) H-
      L.diagonalProfileCorrection (varianceProfilePath v s) H‖≤(δ*|t-s|)*‖H‖ := by
  rw [L.diagonalProfileCorrection_path,L.diagonalProfileCorrection_path,←sub_smul,←Complex.ofReal_sub,
    norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hcor H) (abs_nonneg _)).trans_eq (by ring)

/-- Any selection of the nearby genuine solutions is automatically Lipschitz
along the variance homotopy; no continuity of that selection is assumed. -/
theorem Pencil.profile_dyson_path_lipschitz (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A M : InternalMatrix d)
    (R : ℝ→Fin (N+1)→InternalMatrix d)
    {C m r δ : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hδ : 0≤δ)
    (hM : ‖M‖≤m) (hStable : StableWithBound (L.stability M M) C)
    (hnear : ∀t∈Icc 0 1,‖R t-(fun _=>M)‖≤r)
    (hR : ∀t∈Icc 0 1,∀i,(A-L.profileVariance (varianceProfilePath v t) (R t) i)*R t i=1)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hsmall : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2) :
    ∀t∈Icc 0 1,∀s∈Icc 0 1,‖R t-R s‖≤
      (2*(2+C)*(d+1:ℝ)^2*(m+r)^3*δ)*|t-s| := by
  intro t ht s hs
  simpa only [mul_assoc] using L.profile_dyson_comparison
    (varianceProfilePath v t) (varianceProfilePath v s) A M (R t) (R s)
    hC hm hr hδ (mul_nonneg hδ (abs_nonneg _)) hM hStable (hnear t ht) (hnear s hs)
    (hR t ht) (hR s hs) (L.diagonalProfileCorrection_path_bound v hcor ht)
    (L.diagonalProfileCorrection_path_difference v hcor t s) hsmall

end PolynomialWigner
