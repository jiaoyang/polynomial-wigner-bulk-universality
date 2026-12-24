import PolynomialWigner.ProfileDysonParameter

/-! A selected nonlinear profile branch is continuous when its deterministic
comparison center varies continuously. The strict margin in the comparison
radius supplies a common neighborhood of each spectral parameter. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}
set_option maxHeartbeats 1000000

theorem Pencil.profile_selection_continuousAt (L : Pencil k d)
    {α : Type*} [TopologicalSpace α] (x : α)
    (v : Fin k→Fin (N+1)→ℝ) (A M : α→InternalMatrix d)
    (R : α→Fin (N+1)→InternalMatrix d)
    {C m e r δ : ℝ} (hC : 0≤C) (hm : 0≤m) (he : 0≤e) (her : e<r) (hδ : 0≤δ)
    (hM : ‖M x‖≤m) (hStable : StableWithBound (L.stability (M x) (M x)) C)
    (hcenter : ContinuousAt M x) (hA : ContinuousAt A x)
    (hnear : ∀ᶠy in 𝓝 x,‖R y-(fun _=>M y)‖≤e)
    (hEq : ∀ᶠy in 𝓝 x,∀i,(A y-L.profileVariance v (R y) i)*R y i=1)
    (hcor : ∀H,‖L.diagonalProfileCorrection v H‖≤δ*‖H‖)
    (hsmall : (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*δ)≤1/2) :
    ContinuousAt R x := by
  have hr : 0≤r := he.trans her.le
  have hmargin : ∀ᶠy in 𝓝 x,‖M y-M x‖<r-e := by
    have ht : Tendsto (fun y=>‖M y-M x‖) (𝓝 x) (𝓝 0) := by
      simpa using (hcenter.sub_const (M x)).norm
    exact ht.eventually (gt_mem_nhds (sub_pos.mpr her))
  have hcommon : ∀ᶠy in 𝓝 x,‖R y-(fun _=>M x)‖≤r := by
    filter_upwards [hnear,hmargin] with y hy hmy
    have hconst : ‖(fun _ : Fin (N+1)=>M y)-(fun _=>M x)‖≤r-e := by
      apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr her.le)).mpr
      intro i
      exact hmy.le
    calc
      _ = ‖(R y-(fun _=>M y))+((fun _=>M y)-(fun _=>M x))‖ := by congr 1; abel
      _ ≤ ‖R y-(fun _=>M y)‖+‖(fun _ : Fin (N+1)=>M y)-(fun _=>M x)‖ := norm_add_le _ _
      _ ≤ e+(r-e) := add_le_add hy hconst
      _ = r := by ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun y=>2*(2+C)*(d+1:ℝ)^2*(m+r)^2*‖A y-A x‖)
      (𝓝 x) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((hA.sub_const (A x)).norm)
  apply squeeze_zero' (Eventually.of_forall (fun y=>norm_nonneg (R y-R x))) ?_ hlim
  filter_upwards [hcommon,hEq] with y hy heq
  have hb := L.profile_dyson_parameter_comparison v (A x) (A y) (M x) (R x) (R y)
    hC hm hr hδ hM hStable hcommon.self_of_nhds hy hEq.self_of_nhds heq hcor hsmall
  rwa [norm_sub_rev (R x) (R y)] at hb

end PolynomialWigner
