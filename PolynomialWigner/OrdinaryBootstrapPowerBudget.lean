import PolynomialWigner.OrdinaryBootstrapScales
import PolynomialWigner.BranchSchurPowerBounds
import PolynomialWigner.HighSchurPowerBounds

/-! Exact entrywise and spectral-continuity budgets for the ordinary local-law
bootstrap, at the explicit choices h=γ/16 and ε=γ/256. -/
noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

theorem Pencil.entrywiseImprovementScale_homogeneous (P : Pencil k d)
    (C m r e l w : ℝ) (hw : 0≤w) :
    w*P.entrywiseImprovementScale C m r e l=P.entrywiseImprovementScale C m r (w*e) (w*l) := by
  unfold Pencil.entrywiseImprovementScale
  rw [mul_max_of_nonneg _ _ hw]
  congr 1 <;> ring

theorem Pencil.entrywiseInitialScale_homogeneous (P : Pencil k d)
    (C m e l w : ℝ) (hw : 0≤w) :
    w*P.entrywiseInitialScale C m e l=P.entrywiseInitialScale C m (w*e) (w*l) := by
  unfold Pencil.entrywiseInitialScale
  rw [mul_max_of_nonneg _ _ hw]
  congr 1 <;> ring

theorem Pencil.tendsto_entrywiseImprovementScale_scaled (P : Pencil k d)
    (C m : ℝ) (w r e l : ℕ → ℝ) (hw : ∀N,0≤w N)
    (hr : Tendsto r atTop (𝓝 0))
    (he : Tendsto (fun N=>w N*e N) atTop (𝓝 0))
    (hl : Tendsto (fun N=>w N*l N) atTop (𝓝 0)) :
    Tendsto (fun N=>w N*P.entrywiseImprovementScale C m (r N) (e N) (l N)) atTop (𝓝 0) := by
  have hc : Continuous (fun x : ℝ × ℝ × ℝ=>P.entrywiseImprovementScale C m x.1 x.2.1 x.2.2) := by
    unfold Pencil.entrywiseImprovementScale
    fun_prop
  have ht := hc.continuousAt.tendsto.comp (hr.prodMk_nhds (he.prodMk_nhds hl))
  simp_rw [P.entrywiseImprovementScale_homogeneous _ _ _ _ _ _ (hw _)]
  simpa only [Function.comp_apply,Pencil.entrywiseImprovementScale,mul_zero,zero_mul,add_zero,max_self] using ht

theorem Pencil.tendsto_entrywiseInitialScale_scaled (P : Pencil k d)
    (C m : ℝ) (w e l : ℕ → ℝ) (hw : ∀N,0≤w N)
    (he : Tendsto (fun N=>w N*e N) atTop (𝓝 0))
    (hl : Tendsto (fun N=>w N*l N) atTop (𝓝 0)) :
    Tendsto (fun N=>w N*P.entrywiseInitialScale C m (e N) (l N)) atTop (𝓝 0) := by
  have hc : Continuous (fun x : ℝ × ℝ=>P.entrywiseInitialScale C m x.1 x.2) := by
    unfold Pencil.entrywiseInitialScale
    fun_prop
  have ht := hc.continuousAt.tendsto.comp (he.prodMk_nhds hl)
  simp_rw [P.entrywiseInitialScale_homogeneous _ _ _ _ _ (hw _)]
  simpa only [Function.comp_apply,Pencil.entrywiseInitialScale,mul_zero,add_zero,max_self] using ht

theorem Pencil.tendsto_branchErrorScale_scaled (P : Pencil k d) {γ m q : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) (hq : 0≤q) (C c : ℝ) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.branchErrorScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) C m (c*((N+1:ℕ):ℝ)^(-(γ/16)))
      (q*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  apply P.tendsto_entrywiseImprovementScale_scaled C m _ _ _ _ (by intro N; positivity)
  · have ht := (tendsto_rpow_neg_atTop (show 0<γ/16 by positivity)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [mul_zero] using (tendsto_const_nhds (x:=c)).mul ht
  · exact P.tendsto_branchDysonScale_scaled hγ hγone hm hq
  · exact P.tendsto_branchLinearScale_scaled hγ hγone hm

theorem Pencil.tendsto_highErrorScale_scaled (P : Pencil k d) {γ T : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hT : 0≤T) (C m : ℝ) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*P.highErrorScale
      ((N+1:ℕ):ℝ) (T*((N+1:ℕ):ℝ)^(γ/16)) C m (((N+1:ℕ):ℝ)^(γ/256))) atTop (𝓝 0) := by
  exact P.tendsto_entrywiseInitialScale_scaled C m _ _ _ (by intro N; positivity)
    (P.tendsto_highDysonScale_scaled hγ hγone hT) (P.tendsto_highLinearScale_scaled hγ hγone)

theorem roughRectangleInverseScale_le_power {n γ e : ℝ}
    (hn : 1≤n) (hγ : γ≤1) (he : 0≤e) :
    roughRectangleInverseScale (n^(γ-1)) (n^e)≤8*n^(2*e+1-γ) := by
  have hnp : 0<n := zero_lt_one.trans_le hn
  have hA : n^e≤n^(2*e+1-γ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hid : (n^e)^2/n^(γ-1)=n^(2*e+1-γ) := by
    rw [←Real.rpow_mul_natCast hnp.le,←Real.rpow_sub hnp]
    congr 1
    norm_num
    ring
  unfold roughRectangleInverseScale
  rw [hid]
  nlinarith [Real.rpow_nonneg hnp.le (2*e+1-γ)]

theorem tendsto_rectangleMeshError_scaled {γ K : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hK : 0≤K) :
    Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(γ/16)*
      (rectangleLipschitzScale ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) (((N+1:ℕ):ℝ)^(γ/256)) K*
        ((N+1:ℕ):ℝ)^(γ/16)/((N+1:ℕ):ℝ)^6)) atTop (𝓝 0) := by
  apply squeeze_zero (fun N=>by unfold rectangleLipschitzScale; positivity) _
    (tendsto_spectralMeshErrorPower_scaled hγ hγone K)
  intro N
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rectangleLipschitzScale spectralMeshErrorPower
  gcongr
  · unfold roughRectangleInverseScale
    positivity
  · exact roughRectangleInverseScale_le_power
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hγone (by positivity)

theorem Pencil.eventually_branchErrorScale_le (P : Pencil k d) {γ m q : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hm : 0≤m) (hq : 0≤q) (C c A : ℝ)
    {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,A*P.branchErrorScale
      ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) C m (c*((N+1:ℕ):ℝ)^(-(γ/16)))
      (q*((N+1:ℕ):ℝ)^(γ/16)) (((N+1:ℕ):ℝ)^(γ/256))≤a*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ A ha
  simpa only [neg_neg] using P.tendsto_branchErrorScale_scaled hγ hγone hm hq C c

theorem Pencil.eventually_highErrorScale_le (P : Pencil k d) {γ T : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hT : 0≤T) (C m A : ℝ)
    {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,A*P.highErrorScale
      ((N+1:ℕ):ℝ) (T*((N+1:ℕ):ℝ)^(γ/16)) C m (((N+1:ℕ):ℝ)^(γ/256))≤a*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ A ha
  simpa only [neg_neg] using P.tendsto_highErrorScale_scaled hγ hγone hT C m

theorem eventually_rectangleMeshError_le {γ K : ℝ}
    (hγ : 0<γ) (hγone : γ≤1) (hK : 0≤K) (A : ℝ) {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,A*
      (rectangleLipschitzScale ((N+1:ℕ):ℝ) (((N+1:ℕ):ℝ)^(γ-1)) (((N+1:ℕ):ℝ)^(γ/256)) K*
        ((N+1:ℕ):ℝ)^(γ/16)/((N+1:ℕ):ℝ)^6)≤a*((N+1:ℕ):ℝ)^(-(γ/16)) := by
  apply eventually_le_shiftedNat_rpow_of_scaled_tendsto _ _ A ha
  simpa only [neg_neg] using tendsto_rectangleMeshError_scaled hγ hγone hK

end PolynomialWigner
