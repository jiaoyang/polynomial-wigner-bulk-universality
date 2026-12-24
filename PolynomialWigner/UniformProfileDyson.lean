import PolynomialWigner.ProfileDysonExistence

/-! Uniform nonlinear profile existence for the original Wigner diagonal
variance convention. All constants are chosen before the physical dimension
and before the spectral parameter. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}
set_option maxHeartbeats 1000000

 theorem WignerInput.eventually_exists_profileDyson
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃K : ℝ,0≤K ∧ ∀ᶠN : ℕ in atTop,∀A M : InternalMatrix d,
      (A-L.variance M)*M=1 → ‖M‖≤m → StableWithBound (L.stability M M) C →
      ∃R : Fin (N+1)→InternalMatrix d,
        ‖R-(fun _=>M)‖≤K/((N+1:ℕ):ℝ) ∧
        ∀i,(A-L.profileVariance (W.diagonalVarianceProfile (N+1)) R i)*R i=1 := by
  obtain ⟨b,hb,hcor⟩ := W.actual_diagonalProfileCorrection_bound L
  let q : ℝ := 2*(2+C)
  let K : ℝ := 2*q*(d+1:ℝ)^2*m^3*b
  have hq : 0≤q := by dsimp [q]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hninv : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmall : ∀ᶠN : ℕ in atTop,
      q*((d+1:ℝ)^2*m^2*(((N+1:ℕ):ℝ)⁻¹*b)+
        2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+((N+1:ℕ):ℝ)⁻¹*b))*
          (K/((N+1:ℕ):ℝ)))≤1/2 := by
    have ht : Tendsto (fun N : ℕ=>
        q*((d+1:ℝ)^2*m^2*(((N+1:ℕ):ℝ)⁻¹*b)+
          2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+((N+1:ℕ):ℝ)⁻¹*b))*
            (K/((N+1:ℕ):ℝ)))) atTop (𝓝 0) := by
      have hf : Continuous (fun t : ℝ=>q*((d+1:ℝ)^2*m^2*(t*b)+
          2*((d+1:ℝ)^2*m*(‖L.varianceCLM‖+t*b))*(K*t))) := by fun_prop
      simpa only [mul_zero,zero_mul,add_zero,zero_add,div_eq_mul_inv] using
        (hf.tendsto 0).comp hninv
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h=>h.le)
  refine ⟨K,hK,?_⟩
  filter_upwards [hsmall,W.eventually_profileStability_bounded_inverse L C m hC hm] with N hN hQ
  intro A M hM hMb hStable
  obtain ⟨Q,hQL,hQR,hQnorm⟩ := hQ M hMb hStable
  apply L.exists_profileDyson_of_bounded_inverse (W.diagonalVarianceProfile (N+1)) A M hM Q hQR
    hq hm (show 0≤((N+1:ℕ):ℝ)⁻¹*b by positivity)
    (show 0≤K/((N+1:ℕ):ℝ) by positivity) hQnorm hMb (hcor N)
  · apply le_of_eq
    dsimp [K]
    ring
  · exact hN

/-- Equation (3.6), uniformly throughout the complete regular upper strip.
The matrix equation and the inverse form of the Dyson equation both hold. -/
theorem WignerInput.conditionR_profileDyson_exists
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (D : DysonData L) (E : ℝ) (hR : ConditionR D E) :
    ∃δ K : ℝ,0<δ ∧ 0≤K ∧ ∀ᶠN : ℕ in atTop,∀z : ℂ,
      |z.re-E|<δ → 0<z.im → ∃R : Fin (N+1)→InternalMatrix d,
        ‖R-(fun _=>D.M z)‖≤K/((N+1:ℕ):ℝ) ∧
        ∀i,(R i)⁻¹=L.constant z-L.profileVariance (W.diagonalVarianceProfile (N+1)) R i := by
  obtain ⟨δ,C,hδ,hC,hreg⟩ := hR
  obtain ⟨K,hK,hsol⟩ := W.eventually_exists_profileDyson L C C hC.le hC.le
  refine ⟨δ,K,hδ,hK,?_⟩
  filter_upwards [hsol] with N hN
  intro z hz hy
  obtain ⟨hM,_,hStable⟩ := hreg z hz hy
  have hdyson : (L.constant z-L.variance (D.M z))*D.M z=1 := by
    rw [←D.dyson z hy.ne']
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible z hy.ne'))
  obtain ⟨R,hR,hReq⟩ := hN (L.constant z) (D.M z) hdyson hM hStable
  exact ⟨R,hR,fun i=>Matrix.inv_eq_left_inv (hReq i)⟩

end PolynomialWigner
