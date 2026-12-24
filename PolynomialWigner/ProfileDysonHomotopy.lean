import PolynomialWigner.ProfileDysonComparison

/-! The nonlinear profile solution has a genuine continuous homotopy from
unit variances to the actual diagonal variances. Continuity is proved from
quantitative uniqueness, rather than imposed on a choice of solutions. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}
set_option maxHeartbeats 1400000

lemma Pencil.profileStability_difference_of_correction (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (M : InternalMatrix d)
    {m δ : ℝ} (hm : 0≤m) (hδ : 0≤δ) (hM : ‖M‖≤m)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (H : Fin (N+1)→InternalMatrix d) :
    ‖L.constantProfileStability M H-L.profileStability v M H‖≤
      ((d+1:ℝ)^2*m^2*δ)*‖H‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(H i-M*L.variance (blockVectorMean H)*M)-
    (H i-M*(L.variance (blockVectorMean H)+L.diagonalProfileCorrection v H i)*M)‖≤_
  rw [show (H i-M*L.variance (blockVectorMean H)*M)-
    (H i-M*(L.variance (blockVectorMean H)+L.diagonalProfileCorrection v H i)*M)=
    M*L.diagonalProfileCorrection v H i*M by noncomm_ring]
  calc
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.diagonalProfileCorrection v H i‖)*‖M‖ :=
      (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*m*(δ*‖H‖))*m := by
      gcongr
      exact (norm_le_pi_norm _ i).trans (hcor H)
    _ = _ := by ring

/-- Quantitative hypotheses are independent of the dimension of the profile
vector. The endpoint is an actual continuous family of nonlinear solutions. -/
theorem Pencil.exists_profileDyson_homotopy (L : Pencil k d)
    (v : Fin k→Fin (N+1)→ℝ) (A M : InternalMatrix d)
    {C m δ r : ℝ} (hC : 0≤C) (hm : 0≤m) (hδ : 0≤δ) (hr : 0≤r)
    (hM : (A-L.variance M)*M=1) (hMb : ‖M‖≤m)
    (hStable : StableWithBound (L.stability M M) C)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hbase : (2+C)*((d+1:ℝ)^2*m^2*δ)≤1/2)
    (hforce : (2*(2+C))*((d+1:ℝ)^2*m^3*δ)≤r/2)
    (hsmall : (2*(2+C))*((d+1:ℝ)^2*m^2*δ+
      2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+δ))*r)≤1/2)
    (hcompare : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2) :
    ∃R : ℝ→Fin (N+1)→InternalMatrix d,
      ContinuousOn R (Icc 0 1) ∧ R 0=(fun _=>M) ∧
      (∀t∈Icc 0 1,‖R t-(fun _=>M)‖≤r) ∧
      (∀t∈Icc 0 1,∀i,(A-L.profileVariance (varianceProfilePath v t) (R t) i)*R t i=1) := by
  have hsol (t : ℝ) : ∃R : Fin (N+1)→InternalMatrix d,
      t∈Icc 0 1 → ‖R-(fun _=>M)‖≤r ∧
      ∀i,(A-L.profileVariance (varianceProfilePath v t) R i)*R i=1 := by
    by_cases ht : t∈Icc 0 1
    · have hct := L.diagonalProfileCorrection_path_bound v hcor ht
      obtain ⟨Q,_,hQR,hQ⟩ := finiteDimensional_bounded_inverse_of_perturbation
        (L.constantProfileStabilityLM M) (L.profileStabilityLM (varianceProfilePath v t) M)
        (2+C) ((d+1:ℝ)^2*m^2*δ) (by positivity) (by positivity)
        (L.constantProfileStability_norm_lower_bound M C hC hStable)
        (L.profileStability_difference_of_correction _ M hm hδ hMb hct) hbase
      obtain ⟨R,hR,hReq⟩ := L.exists_profileDyson_of_bounded_inverse _ A M hM Q hQR
        (by positivity : 0≤2*(2+C)) hm hδ hr hQ hMb hct hforce hsmall
      exact ⟨R,fun _=>⟨hR,hReq⟩⟩
    · exact ⟨fun _=>M,fun h=>False.elim (ht h)⟩
  choose R hR using hsol
  have hnear : ∀t∈Icc 0 1,‖R t-(fun _=>M)‖≤r := fun t ht=>(hR t ht).1
  have hEq := fun t ht=>(hR t ht).2
  have hLip := L.profile_dyson_path_lipschitz v A M R hC hm hr hδ hMb hStable hnear hEq hcor hcompare
  have hcont : ContinuousOn R (Icc 0 1) := by
    let B : NNReal := ⟨2*(2+C)*(d+1:ℝ)^2*(m+r)^3*δ,by positivity⟩
    apply (show LipschitzOnWith B R (Icc 0 1) from ?_).continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hLip t ht s hs
  refine ⟨R,hcont,?_,hnear,hEq⟩
  have h0 : (0:ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hT (i : Fin (N+1)) :
      (A-L.profileVariance (varianceProfilePath v 0) (fun _=>M) i)*M=1 := by
    simpa [Pencil.profileVariance,Pencil.diagonalProfileCorrection,blockVectorMean_const] using hM
  have hdiff (H : Fin (N+1)→InternalMatrix d) :
      ‖L.diagonalProfileCorrection (varianceProfilePath v 0) H-
        L.diagonalProfileCorrection (varianceProfilePath v 0) H‖≤(0:ℝ)*‖H‖ := by simp
  have hb := L.profile_dyson_comparison (varianceProfilePath v 0) (varianceProfilePath v 0)
    A M (R 0) (fun _=>M) hC hm hr hδ (le_refl 0) hMb hStable (hnear 0 h0)
    (by simpa using hr) (hEq 0 h0) hT (L.diagonalProfileCorrection_path_bound v hcor h0) hdiff hcompare
  have hz : ‖R 0-(fun _=>M)‖=0 := le_antisymm (by simpa using hb) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end PolynomialWigner
