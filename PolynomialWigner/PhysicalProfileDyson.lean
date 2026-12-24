import PolynomialWigner.ProfileRegularizationLimit
import PolynomialWigner.RegularizedProfileAnalytic

/-! A single actual positive physical profile has all the properties needed
for the diagonal-variance convention: spectral holomorphy, continuity down
to zero damping, uniform approximation and a genuine stability inverse. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder Matrix
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)}
set_option maxHeartbeats 1200000

theorem WignerInput.conditionR_analytic_physical_profileDyson
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ u₀ K K₀ C : ℝ,0<δ ∧ 0<u₀ ∧ 0≤K ∧ 0<K₀ ∧ 0<C ∧
      ∀ᶠN : ℕ in atTop,∃R : ℂ→ℝ→Fin (N+1)→InternalMatrix (Fintype.card ι),
      (∀u∈Icc 0 u₀, AnalyticOnNhd ℂ (fun z=>R z u)
        {z : ℂ | |z.re-E|<δ ∧ 0<z.im}) ∧
      ∀z : ℂ,|z.re-E|<δ → 0<z.im →
        ContinuousOn (R z) (Icc 0 u₀) ∧
        Tendsto (R z) (𝓝[>] 0) (𝓝 (R z 0)) ∧ ∀u∈Icc 0 u₀,
        ‖R z u-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R z u i)).PosSemidef) ∧
        (0<u → ∀i,(hermitianImag (R z u i)).PosDef) ∧
        (∀i,(R z u i).det≠0) ∧
        (∀i,(R z u i)⁻¹=L.regularizedConstant z u-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) (R z u) i) ∧
        (∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z u) H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z u) (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖)) ∧
        ‖R z u-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
  obtain ⟨δ₁,u₁,K,K₀,C,hδ₁,hu₁,hK,hK₀,hC,hprofile⟩ :=
    W.conditionR_continuous_positive_profileDyson S E hR
  obtain ⟨δ₂,u₂,K₂,C₂,hδ₂,hu₂,_,hC₂,hbounds⟩ := S.conditionR_regularizedM_bounds E hR
  refine ⟨min δ₁ δ₂,min u₁ u₂,K,K₀,C,lt_min hδ₁ hδ₂,lt_min hu₁ hu₂,hK,hK₀,hC,?_⟩
  filter_upwards [hprofile,W.eventually_analytic_profile_selection L C₂ C₂ K hC₂.le hC₂.le hK]
    with N hN hAnalytic
  obtain ⟨R,hRprop⟩ := hN
  have hsub : Icc (0:ℝ) (min u₁ u₂) ⊆ Icc 0 u₁ :=
    fun _ hu=>⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have hsub₂ : Icc (0:ℝ) (min u₁ u₂) ⊆ Icc 0 u₂ :=
    fun _ hu=>⟨hu.1,hu.2.trans (min_le_right _ _)⟩
  refine ⟨R,?_,?_⟩
  · intro u hu z hz
    have hz₁ : |z.re-E|<δ₁ := hz.1.trans_le (min_le_left _ _)
    have hz₂ : |z.re-E|<δ₂ := hz.1.trans_le (min_le_right _ _)
    obtain ⟨_,hMb,hStable⟩ := hbounds z hz₂ hz.2 u (hsub₂ hu)
    obtain ⟨_,_,_,_,_,⟨Q,hQL,_,_⟩,_⟩ := (hRprop z hz₁ hz.2).2 u (hsub hu)
    have hstrip : {w : ℂ | |w.re-E|<min δ₁ δ₂ ∧ 0<w.im}∈𝓝 z := by
      apply (IsOpen.inter ?_ (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hz
      exact isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const
    apply hAnalytic u z (fun w=>L.regularizedM w u) (fun w=>R w u)
      (S.continuousAt_regularizedM_spectral hz.2 hu.1) hMb hStable ?_ ?_ Q hQL
    · filter_upwards [hstrip] with w hw
      exact ((hRprop w (hw.1.trans_le (min_le_left _ _)) hw.2).2 u (hsub hu)).1
    · filter_upwards [hstrip] with w hw
      obtain ⟨_,_,_,hdet,hEq,_,_⟩ :=
        (hRprop w (hw.1.trans_le (min_le_left _ _)) hw.2).2 u (hsub hu)
      intro i
      rw [←hEq i]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet i))
  · intro z hz hy
    obtain ⟨hc,hprop⟩ := hRprop z (hz.trans_le (min_le_left _ _)) hy
    exact ⟨hc.mono hsub,continuousOn_damping_interval_tendsto_zero (R z)
      (lt_min hu₁ hu₂) (hc.mono hsub),fun u hu=>hprop u (hsub hu)⟩

/-- Equation (3.6) for the actual undamped physical branch: the profile is
holomorphic, has nonnegative imaginary part, and has a uniform inverse of
its genuine nonlinear stability operator. -/
theorem WignerInput.conditionR_physical_profileDyson_exists
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ K C : ℝ,0<δ ∧ 0≤K ∧ 0<C ∧
      ∀ᶠN : ℕ in atTop,∃R : ℂ→Fin (N+1)→InternalMatrix (Fintype.card ι),
      AnalyticOnNhd ℂ R {z : ℂ | |z.re-E|<δ ∧ 0<z.im} ∧
      ∀z : ℂ,|z.re-E|<δ → 0<z.im →
        ‖R z-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R z i)).PosSemidef) ∧
        (∀i,(R z i).det≠0) ∧
        (∀i,(R z i)⁻¹=L.constant z-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) (R z) i) ∧
        ∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z) H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z) (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖) := by
  obtain ⟨δ,u₀,K,K₀,C,hδ,hu₀,hK,_,hC,hprofile⟩ :=
    W.conditionR_analytic_physical_profileDyson S E hR
  refine ⟨δ,K,C,hδ,hK,hC,?_⟩
  filter_upwards [hprofile] with N hN
  obtain ⟨R,hA,hRprop⟩ := hN
  have h0 : (0:ℝ)∈Icc 0 u₀ := ⟨le_rfl,hu₀.le⟩
  refine ⟨fun z=>R z 0,hA 0 h0,?_⟩
  intro z hz hy
  obtain ⟨_,hPSD,_,hdet,hEq,hQ,hnear⟩ := (hRprop z hz hy).2.2 0 h0
  refine ⟨by simpa only [mul_zero,add_zero] using hnear,hPSD,hdet,?_,hQ⟩
  intro i
  simpa only [Pencil.regularizedConstant_zero] using hEq i

end PolynomialWigner
