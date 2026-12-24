import PolynomialWigner.ProfileSelectionContinuity
import PolynomialWigner.ProfileDysonIFT
import PolynomialWigner.RegularizedProfileDyson
import PolynomialWigner.RegularizedFockAnalytic

/-! Holomorphy of the genuinely selected physical profile. Uniform proximity
and the actual nonlinear equations imply continuity; the true stability
inverse then identifies this selection with the analytic implicit branch. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1500000

lemma FockSchurRealization.continuousAt_regularizedM_spectral
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Pencil k (Fintype.card ι)}
    (S : FockSchurRealization (ι:=ι) L) {z : ℂ} {u : ℝ}
    (hz : 0<z.im) (hu : 0≤u) : ContinuousAt (fun w=>L.regularizedM w u) z := by
  rcases eq_or_lt_of_le hu with rfl|hu
  · have he : (fun w=>L.regularizedM w 0)=ᶠ[𝓝 z] S.M := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
      exact S.regularizedM_zero w hw.ne'
    change Tendsto (fun w=>L.regularizedM w 0) (𝓝 z) (𝓝 (L.regularizedM z 0))
    rw [S.regularizedM_zero z hz.ne']
    exact (S.analyticAt_M z hz.ne').continuousAt.congr' he.symm
  · exact (L.analyticAt_regularizedM hz.le hu).continuousAt

/-- The eventual dimension threshold is uniform in the parameter and in the
choice of nearby solutions. No continuity of that choice is assumed. -/
theorem WignerInput.eventually_analytic_profile_selection
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m K : ℝ) (hC : 0≤C) (hm : 0≤m) (hK : 0≤K) :
    ∀ᶠN : ℕ in atTop,∀u : ℝ,∀z : ℂ,∀M : ℂ→InternalMatrix d,
      ∀R : ℂ→Fin (N+1)→InternalMatrix d,
      ContinuousAt M z → ‖M z‖≤m → StableWithBound (L.stability (M z) (M z)) C →
      (∀ᶠw in 𝓝 z,‖R w-(fun _=>M w)‖≤K/((N+1:ℕ):ℝ)) →
      (∀ᶠw in 𝓝 z,∀i,(L.regularizedConstant w u-
        L.profileVariance (W.diagonalVarianceProfile (N+1)) (R w) i)*R w i=1) →
      ∀Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
      (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z) H)=H) →
      AnalyticAt ℂ R z := by
  obtain ⟨b,hb,hcor⟩ := W.actual_diagonalProfileCorrection_bound L
  have hninv : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall : ∀ᶠN : ℕ in atTop,
      (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*((K+1)/((N+1:ℕ):ℝ))*
        (2*m+(K+1)/((N+1:ℕ):ℝ))+
        (m+(K+1)/((N+1:ℕ):ℝ))^2*(((N+1:ℕ):ℝ)⁻¹*b))≤1/2 := by
    have hf : Continuous (fun t : ℝ=>(2+C)*(d+1:ℝ)^2*
        (‖L.varianceCLM‖*((K+1)*t)*(2*m+(K+1)*t)+(m+(K+1)*t)^2*(t*b))) := by fun_prop
    have ht : Tendsto (fun N : ℕ=>(2+C)*(d+1:ℝ)^2*
        (‖L.varianceCLM‖*((K+1)/((N+1:ℕ):ℝ))*(2*m+(K+1)/((N+1:ℕ):ℝ))+
        (m+(K+1)/((N+1:ℕ):ℝ))^2*(((N+1:ℕ):ℝ)⁻¹*b))) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,add_zero,div_eq_mul_inv] using (hf.tendsto 0).comp hninv
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h=>h.le)
  filter_upwards [hsmall] with N hN
  intro u z M R hcenter hM hStable hnear hEq Q hQ
  apply analyticAt_profileDyson_of_continuous_inverse L _ u z R ?_ hEq Q hQ
  apply L.profile_selection_continuousAt z (W.diagonalVarianceProfile (N+1))
    (fun w=>L.regularizedConstant w u) M R hC hm
    (show 0≤K/((N+1:ℕ):ℝ) by positivity)
    (show K/((N+1:ℕ):ℝ)<(K+1)/((N+1:ℕ):ℝ) from
      (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<((N+1:ℕ):ℝ))).mpr (by linarith))
    (show 0≤((N+1:ℕ):ℝ)⁻¹*b by positivity) hM hStable hcenter ?_ hnear hEq (hcor N) hN
  unfold Pencil.regularizedConstant Pencil.constant
  fun_prop

/-- Every selected bounded physical profile, including its undamped endpoint,
is holomorphic in z throughout a common regular upper strip. -/
theorem WignerInput.conditionR_analytic_regularized_profile_selection
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Pencil k (Fintype.card ι)}
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E)
    (K : ℝ) (hK : 0≤K) :
    ∃δ u₀ : ℝ,0<δ ∧ 0<u₀ ∧ ∀ᶠN : ℕ in atTop,∀u∈Icc 0 u₀,
      ∀R : ℂ→Fin (N+1)→InternalMatrix (Fintype.card ι),
      (∀z : ℂ,|z.re-E|<δ → 0<z.im →
        ‖R z-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ)) →
      (∀z : ℂ,|z.re-E|<δ → 0<z.im →∀i,
        (L.regularizedConstant z u-L.profileVariance (W.diagonalVarianceProfile (N+1)) (R z) i)*R z i=1) →
      (∀z : ℂ,|z.re-E|<δ → 0<z.im →
        ∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          ∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z) H)=H) →
      AnalyticOnNhd ℂ R {z : ℂ | |z.re-E|<δ ∧ 0<z.im} := by
  obtain ⟨δ,u₀,K₀,C,hδ,hu₀,_,hC,hbounds⟩ := S.conditionR_regularizedM_bounds E hR
  refine ⟨δ,u₀,hδ,hu₀,?_⟩
  filter_upwards [W.eventually_analytic_profile_selection L C C K hC.le hC.le hK] with N hN
  intro u hu R hnear hEq hStab z hz
  have hstrip : {w : ℂ | |w.re-E|<δ ∧ 0<w.im}∈𝓝 z := by
    apply (IsOpen.inter ?_ (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hz
    exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
  obtain ⟨_,hM,hStable⟩ := hbounds z hz.1 hz.2 u hu
  obtain ⟨Q,hQ⟩ := hStab z hz.1 hz.2
  apply hN u z (fun w=>L.regularizedM w u) R
    (S.continuousAt_regularizedM_spectral hz.2 hu.1) hM hStable ?_ ?_ Q hQ
  · filter_upwards [hstrip] with w hw
    exact hnear w hw.1 hw.2
  · filter_upwards [hstrip] with w hw
    exact hEq w hw.1 hw.2

end PolynomialWigner
