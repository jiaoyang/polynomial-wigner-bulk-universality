import PolynomialWigner.ProfileDysonComparison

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

lemma Pencil.profile_dyson_parameter_difference (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A B : InternalMatrix d)
    (R T : Fin (N+1)→InternalMatrix d)
    (hR : ∀i,(A-L.profileVariance v R i)*R i=1)
    (hT : ∀i,(B-L.profileVariance v T i)*T i=1) (i : Fin (N+1)) :
    R i-T i=R i*(L.profileVariance v (R-T) i+
      (B-A))*T i := by
  have hRl : R i*(A-L.profileVariance v R i)=1 := Matrix.mul_eq_one_comm.mp (hR i)
  have hd := congrFun ((L.profileVarianceLM v).map_sub R T) i
  change L.profileVariance v (R-T) i=L.profileVariance v R i-L.profileVariance v T i at hd
  have he : L.profileVariance v (R-T) i+
      (B-A) =
      (B-L.profileVariance v T i)-(A-L.profileVariance v R i) := by
    rw [hd]
    unfold Pencil.profileVariance
    abel
  rw [he,mul_sub,sub_mul,mul_assoc, hT i,mul_one, hRl,one_mul]

/-- Stability controls the difference of two nearby genuine nonlinear
solutions by the difference of their affine spectral parameters. -/
theorem Pencil.profile_dyson_parameter_comparison (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A B M : InternalMatrix d)
    (R T : Fin (N+1)→InternalMatrix d)
    {C m r δ : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hδ : 0≤δ)
    (hM : ‖M‖≤m) (hStable : StableWithBound (L.stability M M) C)
    (hRnear : ‖R-(fun _=>M)‖≤r) (hTnear : ‖T-(fun _=>M)‖≤r)
    (hR : ∀i,(A-L.profileVariance v R i)*R i=1)
    (hT : ∀i,(B-L.profileVariance v T i)*T i=1)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hsmall : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2) :
    ‖R-T‖≤2*(2+C)*(d+1:ℝ)^2*(m+r)^2*‖B-A‖ := by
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
  have he (i:Fin (N+1)) : L.constantProfileStability M H i =
      (R i-M)*L.variance (blockVectorMean H)*T i+
      M*L.variance (blockVectorMean H)*(T i-M)+
      R i*L.diagonalProfileCorrection v H i*T i+
      R i*(B-A)*T i := by
    have hd := L.profile_dyson_parameter_difference v A B R T hR hT i
    change H i=R i*(L.variance (blockVectorMean H)+L.diagonalProfileCorrection v H i+
      (B-A))*T i at hd
    change H i-M*L.variance (blockVectorMean H)*M=_
    rw [hd]
    noncomm_ring
  have htriple (U V W : InternalMatrix d) : ‖U*V*W‖≤(d+1:ℝ)^2*‖U‖*‖V‖*‖W‖ := by
    apply (internalMatrix_norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _)).trans_eq
    ring
  have hpoint (i:Fin (N+1)) : ‖L.constantProfileStability M H i‖≤
      (d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)*‖H‖+
        (d+1:ℝ)^2*(m+r)^2*‖B-A‖ := by
    rw [he]
    calc
      _ ≤ ((‖(R i-M)*L.variance (blockVectorMean H)*T i‖+
          ‖M*L.variance (blockVectorMean H)*(T i-M)‖)+
          ‖R i*L.diagonalProfileCorrection v H i*T i‖)+
          ‖R i*(B-A)*T i‖ :=
        (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
          (add_le_add_right (norm_add_le _ _) _)) _)
      _ ≤ ((d+1:ℝ)^2*r*(‖L.varianceCLM‖*‖H‖)*(m+r)+
          (d+1:ℝ)^2*m*(‖L.varianceCLM‖*‖H‖)*r)+
          (d+1:ℝ)^2*(m+r)*(δ*‖H‖)*(m+r)+
          (d+1:ℝ)^2*(m+r)*‖B-A‖*(m+r) := by
        apply add_le_add
        · apply add_le_add
          · apply add_le_add
            · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRi i | exact hS | exact hTn i)
            · exact (htriple _ _ _).trans (by gcongr <;> first | exact hM | exact hS | exact hTi i)
          · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRn i | exact hcorH i | exact hTn i)
        · exact (htriple _ _ _).trans (by gcongr <;> first | exact hRn i | exact hTn i)
      _ = _ := by ring
  have hnorm : ‖L.constantProfileStability M H‖≤
      (d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)*‖H‖+
        (d+1:ℝ)^2*(m+r)^2*‖B-A‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hpoint
  have hb := (L.constantProfileStability_norm_lower_bound M C hC hStable H).trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity : 0≤2+C))
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg H)
  change ‖H‖≤_
  nlinarith


/-- Every choice of exact solutions inside the same stable neighborhood is
continuous in a continuous affine parameter. This is a consequence of the
quantitative comparison, rather than an assumed property of the choice. -/
theorem Pencil.profile_dyson_parameter_continuousOn (L : Pencil k d)
    {α : Type*} [TopologicalSpace α] (s : Set α)
    (v : Fin k→Fin (N+1)→ℝ) (M : InternalMatrix d)
    (A : α→InternalMatrix d) (R : α→Fin (N+1)→InternalMatrix d)
    {C m r δ : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hδ : 0≤δ)
    (hM : ‖M‖≤m) (hStable : StableWithBound (L.stability M M) C)
    (hRnear : ∀t∈s,‖R t-(fun _=>M)‖≤r)
    (hR : ∀t∈s,∀i,(A t-L.profileVariance v (R t) i)*R t i=1)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hsmall : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2)
    (hA : ContinuousOn A s) : ContinuousOn R s := by
  intro x hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun y=>2*(2+C)*(d+1:ℝ)^2*(m+r)^2*‖A y-A x‖)
      (𝓝[s] x) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((hA x hx).sub_const (A x)).norm)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun y=>norm_nonneg (R y-R x))) ?_ hlim
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  have h := L.profile_dyson_parameter_comparison v (A x) (A y) M (R x) (R y)
    hC hm hr hδ hM hStable (hRnear x hx) (hRnear y hy) (hR x hx) (hR y hy) hcor hsmall
  rwa [norm_sub_rev (R x) (R y)] at h

end PolynomialWigner
