import PolynomialWigner.DysonBranchContinuation
import PolynomialWigner.ProfileStabilityPerturbation

/-! Uniform small-damping control of a genuine continuous Dyson branch.
A first-exit argument removes the smallness premise, and a quantitative
linear perturbation proves stability of the regularized branch. -/
noncomputable section
open scoped Topology
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1200000

lemma Pencil.sameSignStability_difference_norm_le (L : Pencil k d)
    (M R H : InternalMatrix d) {m r : ℝ} (hm : 0≤m) (hr : 0≤r)
    (hM : ‖M‖≤m) (hR : ‖R-M‖≤r) :
    ‖L.stability M M H-L.stability R R H‖≤
      ((d+1:ℝ)^2*‖L.varianceCLM‖*r*(2*m+r))*‖H‖ := by
  have hRn : ‖R‖≤m+r := by
    have h := norm_add_le (R-M) M
    rw [sub_add_cancel] at h
    linarith
  have hS := L.varianceCLM.le_opNorm H
  change ‖L.variance H‖≤‖L.varianceCLM‖*‖H‖ at hS
  unfold Pencil.stability
  rw [show (H-M*L.variance H*M)-(H-R*L.variance H*R)=
    (R-M)*L.variance H*R+M*L.variance H*(R-M) by noncomm_ring]
  calc
    _ ≤ ‖(R-M)*L.variance H*R‖+‖M*L.variance H*(R-M)‖ := norm_add_le _ _
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*‖R-M‖*‖L.variance H‖)*‖R‖+
        (d+1:ℝ)*((d+1:ℝ)*‖M‖*‖L.variance H‖)*‖R-M‖ := by
      apply add_le_add
      · exact (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
      · exact (internalMatrix_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (internalMatrix_norm_mul_le _ _) (by positivity)) (norm_nonneg _))
    _ ≤ (d+1:ℝ)*((d+1:ℝ)*r*(‖L.varianceCLM‖*‖H‖))*(m+r)+
        (d+1:ℝ)*((d+1:ℝ)*m*(‖L.varianceCLM‖*‖H‖))*r := by gcongr
    _ = _ := by ring

lemma Pencil.sameSignStability_of_near (L : Pencil k d) (M R : InternalMatrix d)
    {C m r : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0≤r)
    (hM : ‖M‖≤m) (hR : ‖R-M‖≤r) (hStable : StableWithBound (L.stability M M) C)
    (hsmall : C*((d+1:ℝ)^2*‖L.varianceCLM‖*r*(2*m+r))≤1/2) :
    StableWithBound (L.stability R R) (2*C) := by
  obtain ⟨Q,hQL,hQR,hQnorm⟩ := finiteDimensional_bounded_inverse_of_perturbation
    (L.stabilityLM M M) (L.stabilityLM R R) C
    ((d+1:ℝ)^2*‖L.varianceCLM‖*r*(2*m+r)) hC (by positivity)
    hStable.norm_le (L.sameSignStability_difference_norm_le M R · hm hr hM hR) hsmall
  exact ⟨Q,hQL,hQR,hQnorm⟩

lemma Pencil.regularized_dyson_source (L : Pencil k d) (A R : InternalMatrix d)
    (u : ℝ) (hR : (A-((u:ℂ)*Complex.I) • (1:InternalMatrix d)-L.variance R)*R=1) :
    (A-L.variance R)*R=1+((u:ℂ)*Complex.I) • R := by
  have he : (A-((u:ℂ)*Complex.I) • (1:InternalMatrix d)-L.variance R)*R =
      (A-L.variance R)*R-((u:ℂ)*Complex.I) • R := by
    rw [show A-((u:ℂ)*Complex.I) • (1:InternalMatrix d)-L.variance R=
      (A-L.variance R)-((u:ℂ)*Complex.I) • (1:InternalMatrix d) by abel]
    rw [sub_mul,smul_mul_assoc,one_mul]
  rw [he] at hR
  exact sub_eq_iff_eq_add.mp hR

/-- At any fixed stable solution, continuity of the actual regularized Dyson
family is enough to identify its small branch uniformly in the base matrix. -/
theorem Pencil.regularized_dyson_path_bound (L : Pencil k d)
    {C m r u₀ K : ℝ} (hC : 0≤C) (hm : 0≤m) (hr : 0<r) (hr1 : r≤1)
    (hu₀ : 0<u₀) (hK : 0≤K)
    (hKbound : 2*C*(d+1:ℝ)*m*(m+1)≤K)
    (hsmall : (C*(d+1:ℝ)^2*m*‖L.varianceCLM‖)*r≤1/2)
    (hgain : K*u₀<r)
    (A M : InternalMatrix d) (R : ℝ → InternalMatrix d)
    (hM : M*(A-L.variance M)=1) (hMn : ‖M‖≤m)
    (hStable : StableWithBound (L.stability M M) C)
    (hcont : ContinuousOn R (Ici 0)) (hzero : R 0=M)
    (hDyson : ∀u:ℝ,0<u → (A-((u:ℂ)*Complex.I) • (1:InternalMatrix d)-L.variance (R u))*R u=1) :
    ∀u∈Icc 0 u₀,‖R u-M‖≤K*u := by
  have hlocal (u:ℝ) (hu: u∈Icc 0 u₀) (hnear : ‖R u-M‖≤r) : ‖R u-M‖≤K*u := by
    by_cases hu0 : u=0
    · simp [hu0,hzero]
    have hu' : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hRn : ‖R u‖≤m+1 := by
      have h := norm_add_le (R u-M) M
      rw [sub_add_cancel] at h
      linarith
    have hs : (C*(d+1:ℝ)^2*‖M‖*‖L.varianceCLM‖)*‖R u-M‖≤1/2 := by
      apply le_trans _ hsmall
      gcongr
    have hb := L.approximate_dyson_small_error_bound A M (R u) (((u:ℂ)*Complex.I) • R u)
      hM (L.regularized_dyson_source A (R u) u (hDyson u hu')) C hC hStable hs
    have hn : ‖((u:ℂ)*Complex.I) • R u‖=u*‖R u‖ := by
      rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu',Complex.norm_I,mul_one]
    rw [hn] at hb
    calc
      _ ≤ 2*C*(d+1:ℝ)*‖M‖*(u*‖R u‖) := hb
      _ ≤ 2*C*(d+1:ℝ)*m*(u*(m+1)) := by gcongr
      _ = (2*C*(d+1:ℝ)*m*(m+1))*u := by ring
      _ ≤ K*u := mul_le_mul_of_nonneg_right hKbound hu.1
  have hbranch := branch_bound_on_preconnected isPreconnected_Icc
    (fun u=>‖R u-M‖) (((hcont.mono (fun u hu=>hu.1)).sub continuousOn_const).norm)
    (K*u₀) r hgain (fun u hu hnear=>(hlocal u hu hnear).trans
      (mul_le_mul_of_nonneg_left hu.2 hK))
    (show (0:ℝ)∈Icc 0 u₀ from ⟨le_rfl,hu₀.le⟩) (by simpa [hzero] using hr)
  intro u hu
  exact hlocal u hu ((hbranch u hu).trans hgain.le)

/-- Constants are chosen before the base point and before its regularized
family. Thus the result applies uniformly over a whole Condition R strip. -/
theorem Pencil.exists_uniform_regularized_dyson_bounds (L : Pencil k d)
    (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃u₀ K : ℝ,0<u₀ ∧ 0<K ∧ ∀(A M : InternalMatrix d) (R : ℝ → InternalMatrix d),
      M*(A-L.variance M)=1 → ‖M‖≤m → StableWithBound (L.stability M M) C →
      ContinuousOn R (Ici 0) → R 0=M →
      (∀u:ℝ,0<u → (A-((u:ℂ)*Complex.I) • (1:InternalMatrix d)-L.variance (R u))*R u=1) →
      ∀u∈Icc 0 u₀,‖R u-M‖≤K*u ∧ ‖R u‖≤m+1 ∧ StableWithBound (L.stability (R u) (R u)) (2*C) := by
  let A₀ := C*(d+1:ℝ)^2*m*‖L.varianceCLM‖
  let B₀ := C*(d+1:ℝ)^2*‖L.varianceCLM‖
  let r := (4*(1+A₀+B₀*(2*m+1)))⁻¹
  let K := 1+2*C*(d+1:ℝ)*m*(m+1)
  let u₀ := r/(2*K)
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0≤B₀ := by dsimp [B₀]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  have hu₀ : 0<u₀ := by dsimp [u₀]; positivity
  have hr1 : r≤1 := by
    dsimp [r]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hre : (4*(1+A₀+B₀*(2*m+1)))*r=1 := mul_inv_cancel₀ (by positivity)
  have hAr : A₀*r≤1/2 := by nlinarith [mul_nonneg (mul_nonneg hB₀ (by positivity : 0≤2*m+1)) hr.le]
  have hBr : B₀*r*(2*m+r)≤1/2 := by
    have hrr := mul_le_mul_of_nonneg_left hr1 (mul_nonneg hB₀ hr.le)
    nlinarith
  have hgain : K*u₀<r := by
    calc
      _ = r/2 := by dsimp [u₀]; field_simp [hK.ne']; ring
      _ < r := by linarith
  refine ⟨u₀,K,hu₀,hK,?_⟩
  intro A M R hM hMn hStable hcont hzero hDyson u hu
  have hb := L.regularized_dyson_path_bound hC hm hr hr1 hu₀ hK.le
    (show 2*C*(d+1:ℝ)*m*(m+1)≤K by dsimp [K]; linarith) hAr hgain
    A M R hM hMn hStable hcont hzero hDyson u hu
  have hnear : ‖R u-M‖≤r := hb.trans ((mul_le_mul_of_nonneg_left hu.2 hK.le).trans hgain.le)
  refine ⟨hb,?_,L.sameSignStability_of_near M (R u) hC hm hr.le hMn hnear hStable ?_⟩
  · have h := norm_add_le (R u-M) M
    rw [sub_add_cancel] at h
    linarith
  · convert hBr using 1
    dsimp [B₀]
    ring

end PolynomialWigner
