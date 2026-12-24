import PolynomialWigner.ProfileDysonQuadratic
import PolynomialWigner.PerturbedProfileStability

/-! Uniform inverse stability at every vector within O(1/N) of the stable
physical constant profile, for the original Wigner diagonal variances. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1000000

 theorem WignerInput.eventually_variableProfileStability_bounded_inverse
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m K : ℝ) (hC : 0≤C) (hm : 0≤m) (hK : 0≤K) :
    ∀ᶠN : ℕ in atTop,∀M : InternalMatrix d,∀R : Fin (N+1)→InternalMatrix d,
      ‖M‖≤m → StableWithBound (L.stability M M) C →
      ‖R-(fun _=>M)‖≤K/((N+1:ℕ):ℝ) →
      ∃Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
        (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
        (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
        (∀H,‖Q H‖≤(4*(2+C))*‖H‖) := by
  obtain ⟨b,hb,hcor⟩ := W.actual_diagonalProfileCorrection_bound L
  have hninv : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall : ∀ᶠN : ℕ in atTop,
      (2*(2+C))*((d+1:ℝ)^2*(‖L.varianceCLM‖+((N+1:ℕ):ℝ)⁻¹*b)*
        (K/((N+1:ℕ):ℝ))*(2*m+K/((N+1:ℕ):ℝ)))≤1/2 := by
    have ht : Tendsto (fun N : ℕ=>
        (2*(2+C))*((d+1:ℝ)^2*(‖L.varianceCLM‖+((N+1:ℕ):ℝ)⁻¹*b)*
          (K/((N+1:ℕ):ℝ))*(2*m+K/((N+1:ℕ):ℝ)))) atTop (𝓝 0) := by
      have hf : Continuous (fun t : ℝ=>(2*(2+C))*
          ((d+1:ℝ)^2*(‖L.varianceCLM‖+t*b)*(K*t)*(2*m+K*t))) := by fun_prop
      simpa only [mul_zero,zero_mul,add_zero,div_eq_mul_inv] using (hf.tendsto 0).comp hninv
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h=>h.le)
  filter_upwards [hsmall,W.eventually_profileStability_bounded_inverse L C m hC hm] with N hN hQ
  intro M R hMb hStable hR
  obtain ⟨Q₀,hleft,_,hQbound⟩ := hQ M hMb hStable
  obtain ⟨Q,hQL,hQR,hQb⟩ := L.variableProfileStability_bounded_inverse_of_inverse
    (W.diagonalVarianceProfile (N+1)) M R Q₀ (2*(2+C)) m (K/((N+1:ℕ):ℝ))
    (‖L.varianceCLM‖+((N+1:ℕ):ℝ)⁻¹*b)
    (by positivity) hm (by positivity) (by positivity) hMb hR
    (L.profileVariance_norm_le _ (by positivity) (hcor N)) hleft hQbound hN
  refine ⟨Q,hQL,hQR,?_⟩
  intro H
  convert hQb H using 1 <;> ring

end PolynomialWigner
