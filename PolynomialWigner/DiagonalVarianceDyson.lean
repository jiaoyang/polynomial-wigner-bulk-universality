import PolynomialWigner.UniformProfileDyson
import PolynomialWigner.UniformProfileStability

/-! Lemma 3.2, equation (3.6): the actual Wigner diagonal-variance profile has
a nonlinear Dyson solution within O(1/N) of the regular physical branch, and
the linearized profile stability at that solution has a uniform inverse. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ}

 theorem WignerInput.eventually_exists_stable_profileDyson
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃K : ℝ,0≤K ∧ ∀ᶠN : ℕ in atTop,∀A M : InternalMatrix d,
      (A-L.variance M)*M=1 → ‖M‖≤m → StableWithBound (L.stability M M) C →
      ∃R : Fin (N+1)→InternalMatrix d,
        ‖R-(fun _=>M)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(R i).det≠0) ∧
        (∀i,(R i)⁻¹=A-L.profileVariance (W.diagonalVarianceProfile (N+1)) R i) ∧
        ∃Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
          (∀H,‖Q H‖≤(4*(2+C))*‖H‖) := by
  obtain ⟨K,hK,hsol⟩ := W.eventually_exists_profileDyson L C m hC hm
  refine ⟨K,hK,?_⟩
  filter_upwards [hsol,W.eventually_variableProfileStability_bounded_inverse L C m K hC hm hK]
    with N hN hstab
  intro A M hM hMb hStable
  obtain ⟨R,hR,hReq⟩ := hN A M hM hMb hStable
  exact ⟨R,hR,(fun i=>Matrix.det_ne_zero_of_left_inverse (hReq i)),
    (fun i=>Matrix.inv_eq_left_inv (hReq i)),hstab M R hMb hStable hR⟩

/-- The nonlinear profile solution and its actual stability inverse are
uniform for all upper-half-plane heights in a Condition R strip. -/
theorem WignerInput.conditionR_stable_profileDyson_exists
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (L : Pencil k d) (D : DysonData L) (E : ℝ) (hR : ConditionR D E) :
    ∃δ K C : ℝ,0<δ ∧ 0≤K ∧ 0<C ∧ ∀ᶠN : ℕ in atTop,∀z : ℂ,
      |z.re-E|<δ → 0<z.im → ∃R : Fin (N+1)→InternalMatrix d,
        ‖R-(fun _=>D.M z)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(R i).det≠0) ∧
        (∀i,(R i)⁻¹=L.constant z-L.profileVariance (W.diagonalVarianceProfile (N+1)) R i) ∧
        ∃Q:(Fin (N+1)→InternalMatrix d)→ₗ[ℂ](Fin (N+1)→InternalMatrix d),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) R (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖) := by
  obtain ⟨δ,C,hδ,hC,hreg⟩ := hR
  obtain ⟨K,hK,hsol⟩ := W.eventually_exists_stable_profileDyson L C C hC.le hC.le
  refine ⟨δ,K,4*(2+C),hδ,hK,by positivity,?_⟩
  filter_upwards [hsol] with N hN
  intro z hz hy
  obtain ⟨hM,_,hStable⟩ := hreg z hz hy
  have hdyson : (L.constant z-L.variance (D.M z))*D.M z=1 := by
    rw [←D.dyson z hy.ne']
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible z hy.ne'))
  exact hN (L.constant z) (D.M z) hdyson hM hStable

end PolynomialWigner
