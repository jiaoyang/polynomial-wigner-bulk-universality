import PolynomialWigner.ProfileDysonHomotopy
import PolynomialWigner.UniformProfileStability

/-! Uniform construction of the actual Wigner diagonal-variance homotopy.
Its O(1/N) radius and inverse bound are chosen before the spectral data. -/
noncomputable section
open scoped BigOperators Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1400000

theorem WignerInput.eventually_exists_profileDyson_homotopy
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃K : ℝ,0≤K ∧ ∀ᶠN : ℕ in atTop,∀A M : InternalMatrix d,
      (A-L.variance M)*M=1 → ‖M‖≤m → StableWithBound (L.stability M M) C →
      ∃R : ℝ→Fin (N+1)→InternalMatrix d,
        ContinuousOn R (Icc 0 1) ∧ R 0=(fun _=>M) ∧
        (∀t∈Icc 0 1,‖R t-(fun _=>M)‖≤K/((N+1:ℕ):ℝ)) ∧
        (∀t∈Icc 0 1,∀i,(A-L.profileVariance
          (varianceProfilePath (W.diagonalVarianceProfile (N+1)) t) (R t) i)*R t i=1) ∧
        ∃Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R 1) H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R 1) (Q H)=H) ∧
          (∀H,‖Q H‖≤(4*(2+C))*‖H‖) := by
  obtain ⟨b,hb,hcor⟩ := W.actual_diagonalProfileCorrection_bound L
  let K : ℝ := 4*(2+C)*(d+1:ℝ)^2*m^3*b
  have hK : 0≤K := by dsimp [K]; positivity
  let f₁ : ℝ→ℝ := fun t=>(2+C)*((d+1:ℝ)^2*m^2*(t*b))
  let f₂ : ℝ→ℝ := fun t=>(2*(2+C))*((d+1:ℝ)^2*m^2*(t*b)+
    2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+t*b))*(K*t))
  let f₃ : ℝ→ℝ := fun t=>(2+C)*(d+1:ℝ)^2*
    (‖L.varianceCLM‖*(K*t)*(2*m+K*t)+(m+K*t)^2*(t*b))
  have hninv : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall : ∀ᶠN : ℕ in atTop,
      f₁ (((N+1:ℕ):ℝ)⁻¹)+f₂ (((N+1:ℕ):ℝ)⁻¹)+f₃ (((N+1:ℕ):ℝ)⁻¹)≤1/2 := by
    have hf : Continuous (fun t=>f₁ t+f₂ t+f₃ t) := by dsimp [f₁,f₂,f₃]; fun_prop
    have ht : Tendsto (fun N : ℕ=>f₁ (((N+1:ℕ):ℝ)⁻¹)+f₂ (((N+1:ℕ):ℝ)⁻¹)+
        f₃ (((N+1:ℕ):ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa [f₁,f₂,f₃] using (hf.tendsto 0).comp hninv
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h=>h.le)
  refine ⟨K,hK,?_⟩
  filter_upwards [hsmall,W.eventually_variableProfileStability_bounded_inverse L C m K hC hm hK]
    with N hN hstab
  intro A M hM hMb hStable
  have h₁ : 0≤f₁ (((N+1:ℕ):ℝ)⁻¹) := by dsimp [f₁]; positivity
  have h₂ : 0≤f₂ (((N+1:ℕ):ℝ)⁻¹) := by dsimp [f₂]; positivity
  have h₃ : 0≤f₃ (((N+1:ℕ):ℝ)⁻¹) := by dsimp [f₃]; positivity
  have hb₁ : f₁ (((N+1:ℕ):ℝ)⁻¹)≤1/2 := by linarith
  have hb₂ : f₂ (((N+1:ℕ):ℝ)⁻¹)≤1/2 := by linarith
  have hb₃ : f₃ (((N+1:ℕ):ℝ)⁻¹)≤1/2 := by linarith
  obtain ⟨R,hcont,hzero,hnear,hReq⟩ := L.exists_profileDyson_homotopy
    (W.diagonalVarianceProfile (N+1)) A M hC hm
    (show 0≤((N+1:ℕ):ℝ)⁻¹*b by positivity)
    (show 0≤K/((N+1:ℕ):ℝ) by positivity) hM hMb hStable (hcor N)
    hb₁ (by dsimp [K]; apply le_of_eq; ring)
    (by simpa only [f₂,div_eq_mul_inv] using hb₂)
    (by simpa only [f₃,div_eq_mul_inv] using hb₃)
  refine ⟨R,hcont,hzero,hnear,hReq,?_⟩
  exact hstab M (R 1) hMb hStable (hnear 1 (by constructor <;> norm_num))

end PolynomialWigner
