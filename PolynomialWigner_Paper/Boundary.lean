import PolynomialWigner.FockBoundaryDensity
import PolynomialWigner.BoundaryStability
import PolynomialWigner.StabilityCompactBounds

/-! Lemma 3.6 with the interval and constant in (R) kept as parameters. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Filter MeasureTheory
open scoped Topology Matrix ComplexOrder
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 480000
variable {k d : ℕ} {P : Pencil k d}

def StripR (D : DysonData P) (E δ C : ℝ) : Prop :=
  ∀ z : ℂ, |z.re - E| < δ → 0 < z.im →
    ‖D.M z‖ ≤ C ∧ ‖(D.M z)⁻¹‖ ≤ C * (1 + ‖z‖) ∧
      StableWithBound (P.stability (D.M z) (D.M z)) C

variable (D : DysonData P) {E δ C x : ℝ} (hC : 0 < C) (h : StripR D E δ C)
  (hh : UpperHolomorphic D) (hx : |x-E| < δ)

include hC h hx in
theorem stripRegular : ConditionR D x := by
  refine ⟨δ-|x-E|,C,sub_pos.mpr hx,hC,fun z hz => h z ?_⟩
  apply lt_of_le_of_lt (abs_sub_le z.re x E)
  linarith

include hC h hh hx in
theorem verticalBound (η : ℝ) (hη : 0 < η) :
    ‖D.M ((x:ℂ) + η * Complex.I) - dysonBoundaryValue D x‖ ≤ C^3 * η := by
  have hLip : LipschitzOnWith ⟨C^3,(pow_pos hC 3).le⟩ D.M (upperStrip E δ) := by
    apply (convex_upperStrip E δ).lipschitzOnWith_of_nnnorm_deriv_le
    · exact fun z hz => hh z hz.2
    intro z hz
    have hr : |z.re - E| < δ := abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    obtain ⟨hn,_,hs⟩ := h z hr hz.2
    exact dyson_derivative_norm_le D hz.2.ne' (hh z hz.2).hasDerivAt hC.le hn hs
  let z := fun t : ℝ => (x:ℂ) + t * Complex.I
  have hm (t) (ht : 0 < t) : z t ∈ upperStrip E δ := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    simp [z,upperStrip,ht]
    constructor <;> linarith
  have hl := conditionR_tendsto_boundaryValue D x (stripRegular D hC h hx) hh
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hc : Continuous z := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have he : dist (z η) (x:ℂ) = η := by simp [z,dist_eq_norm,abs_of_pos hη]
  have h1 : Tendsto (fun t => dist (D.M (z η)) (D.M (z t))) (𝓝[>] (0:ℝ))
      (𝓝 (dist (D.M (z η)) (dysonBoundaryValue D x))) := tendsto_const_nhds.dist hl
  have h2 : Tendsto (fun t => C^3 * dist (z η) (z t)) (𝓝[>] (0:ℝ))
      (𝓝 (C^3 * dist (z η) (x:ℂ))) := tendsto_const_nhds.mul (tendsto_const_nhds.dist hz)
  rw [he] at h2
  rw [← dist_eq_norm]
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact hLip.dist_le_mul _ (hm η hη) _ (hm t ht)

theorem bothFixed (P : Pencil k d) (x : ℝ) (M : InternalMatrix d)
    (he : (P.constant x - P.variance M) * M = 1) :
    let Q := hermitianImag M
    Q = M * P.variance Q * Mᴴ ∧ Q = Mᴴ * P.variance Q * M := by
  have hm := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,(P.constant_hermitian x).eq,
    P.variance_conjTranspose,Matrix.conjTranspose_one] at hm
  have hc : 2 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hj : M - Mᴴ = (2 * Complex.I) • hermitianImag M := by
    rw [hermitianImag,smul_inv_smul₀ hc]
  constructor
  · exact mixed_density_fixed (varianceMap P.K) _ _ _ _ _ hc (Matrix.mul_eq_one_comm.mp he)
      (Matrix.mul_eq_one_comm.mp hm) hj
  · apply mixed_density_fixed (varianceMap P.K) _ _ _ _ _ (neg_ne_zero.mpr hc) hm he
    rw [neg_smul,← hj,neg_sub]

include hC h hh hx in
theorem boundaryAnalytic : AnalyticAt ℝ (dysonBoundaryValue D) x := by
  obtain ⟨F,hF,hg,_,_⟩ := conditionR_upper_analytic_continuation D x (stripRegular D hC h hx) hh
  have ha : AnalyticAt ℝ (fun t : ℝ => F t) x :=
    (hF.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
  apply ha.congr
  filter_upwards [dysonBoundaryValue_eventually_eq D hF hg] with t ht
  exact ht.symm

include hC h hh hx in
theorem boundaryValues (μ : Measure ℝ)
    (hst : ∀ z : ℂ, 0 < z.im → D.M z 0 0 = ∫ t, ((t : ℂ) - z)⁻¹ ∂μ) :
    let M := dysonBoundaryValue D x
    let Q := hermitianImag M
    Tendsto (fun η : ℝ => D.M ((x:ℂ) + η * Complex.I)) (𝓝[>] 0) (𝓝 M) ∧
    Tendsto (fun η : ℝ => D.M ((x:ℂ) - η * Complex.I)) (𝓝[>] 0) (𝓝 Mᴴ) ∧
    (∀ η : ℝ, 0 < η → ‖D.M ((x:ℂ) + η * Complex.I) - M‖ ≤ C^3 * η) ∧
    AnalyticAt ℝ (dysonBoundaryValue D) x ∧ IsUnit M ∧
    M⁻¹ = P.constant x - P.variance M ∧
    StableWithBound (P.stability M M) C ∧ StableWithBound (P.stability Mᴴ Mᴴ) C ∧
    Q = M * P.variance Q * Mᴴ ∧ Q = Mᴴ * P.variance Q * M ∧
    (Q 0 0).re = Real.pi * stieltjesBoundaryDensity μ x := by
  let M := dysonBoundaryValue D x
  have hl := conditionR_tendsto_boundaryValue D x (stripRegular D hC h hx) hh
  have he := dyson_boundary_identity_of_tendsto D x hl
  have hs : StableWithBound (P.stability M M) C := by
    apply stability_at_limit P hl hl
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (h _ (by simpa using hx) (by simpa using ht)).2.2
  have hf := bothFixed P x M he
  refine ⟨hl,dyson_lower_limit_of_upper D x hl,verticalBound D hC h hh hx,
    boundaryAnalytic D hC h hh hx,?_,Matrix.inv_eq_left_inv he,hs,
    stableWithBound_adjoint P M hs,hf.1,hf.2,?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det M).mpr (Matrix.isUnit_det_of_left_inverse he)
  · rw [hermitianImag_diagonal_re,stieltjesBoundaryDensity_eq_of_matrix_limit D μ hst x hl,
      mul_div_cancel₀ _ Real.pi_ne_zero]

#print axioms boundaryValues
end PolynomialWigner.Paper45
