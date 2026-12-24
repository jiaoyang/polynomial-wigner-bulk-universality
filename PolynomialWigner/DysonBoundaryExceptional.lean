import PolynomialWigner.AlgebraicBranchRegularity
import PolynomialWigner.StabilityDeterminant

/-!
# Boundary stability outside a constructed finite set

The nonzero constant coefficient of a global stability-determinant relation
excludes zero boundary determinants after analytic continuation. This combines
the finite branch singularities and finite stability zeros in Proposition 2.5.
-/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace PolynomialWigner

/-- A polynomial identity for an upper branch extends to every continuous
boundary value agreeing with that branch. -/
theorem bivariate_relation_at_upper_boundary (Q : ℂ[X][X]) (f g : ℂ → ℂ) (E : ℝ)
    (hRelation : ∀ w : ℂ, 0 < w.im → Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0)
    (hg : ContinuousAt g E)
    (hAgree : ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → f w = g w) :
    Q.eval₂ (Polynomial.evalRingHom (E : ℂ)) (g E) = 0 := by
  have hw := upperVerticalSequence_tendsto E
  have hPair := hw.prodMk_nhds (hg.tendsto.comp hw)
  have hLim := ((bivariate_eval_contDiff Q).continuous.tendsto ((E : ℂ), g E)).comp hPair
  have hEq : ∀ᶠ n in atTop,
      Q.eval₂ (Polynomial.evalRingHom (upperVerticalSequence E n))
        (g (upperVerticalSequence E n)) = 0 := by
    filter_upwards [hw.eventually hAgree] with n hn
    rw [← hn (upperVerticalSequence_upper E n)]
    exact hRelation _ (upperVerticalSequence_upper E n)
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hEq.mono fun _ hn => hn.symm))

/-- A nonzero constant coefficient excludes a zero continued boundary value. -/
theorem nonzero_at_upper_boundary_of_polynomial (Q : ℂ[X][X]) (f g : ℂ → ℂ) (E : ℝ)
    (hRelation : ∀ w : ℂ, 0 < w.im → Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0)
    (hg : ContinuousAt g E)
    (hAgree : ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → f w = g w)
    (hConstant : (Q.coeff 0).eval (E : ℂ) ≠ 0) : g E ≠ 0 := by
  intro hzero
  have h := bivariate_relation_at_upper_boundary Q f g E hRelation hg hAgree
  rw [hzero, Polynomial.eval₂_at_zero] at h
  exact hConstant h

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {L : Pencil k d}

/-- The actual same-sign stability determinant has a global polynomial
relation with nonzero constant coefficient. -/
theorem upper_stabilityDeterminant_polynomial_relation (D : DysonData L)
    (hHol : UpperHolomorphic D) (z : ℂ) (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧ ∀ w : ℂ, 0 < w.im →
      Q.eval₂ (Polynomial.evalRingHom w) (L.stabilityDeterminant (D.M w) (D.M w)) = 0 := by
  have hM := hHol.analyticOnNhd z hz
  have hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (D.M w)) * D.M w = 1 := by
    have hPos : ∀ᶠ w in 𝓝 z, 0 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [hPos] with w hw
    rw [← D.dyson w (ne_of_gt hw)]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w (ne_of_gt hw)))
  let f : ℂ → ℂ := fun w => L.stabilityDeterminant (D.M w) (D.M w)
  have hf : AnalyticOnNhd ℂ f {w : ℂ | 0 < w.im} := fun w hw =>
    analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K
      (hHol.analyticOnNhd w hw) (hHol.analyticOnNhd w hw))
  obtain ⟨Q, hQ, hConst, hNear⟩ := analytic_algebraic_nonzero_polynomial_relation f (hf z hz)
    (analytic_dyson_stabilityDeterminant_algebraic L D.M hM hDyson hStable)
    (L.stabilityDeterminant_ne_zero (D.M z) (D.M z) hStable)
  exact ⟨Q, hQ, hConst, bivariate_relation_on_connected Q hf
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected hz hNear⟩

/-- Outside a finite exceptional set the physical upper branch has a local
matrix analytic continuation with injective boundary stability, and its
stability determinant stays nonzero throughout an entire vertical strip. -/
theorem upper_dyson_finite_stable_boundary_exceptional_set (D : DysonData L)
    (hHol : UpperHolomorphic D) (z : ℂ) (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      (∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F E ∧
        (∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → D.M w = F w) ∧
        Function.Injective (L.stability (F E) (F E))) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, |w.re - E| < δ → 0 < w.im →
        L.stabilityDeterminant (D.M w) (D.M w) ≠ 0) := by
  obtain ⟨branchBad, hBranchFinite, hContinuation⟩ :=
    upper_dyson_finite_boundary_exceptional_set D hHol z hz hStable
  obtain ⟨Q, _, hConstant, hRelation⟩ := upper_stabilityDeterminant_polynomial_relation D hHol z hz hStable
  let exceptional := branchBad ∪ algebraicZeroExceptional Q
  refine ⟨exceptional, hBranchFinite.union
    (algebraicZeroExceptional_finite_of_constant_nonzero Q hConstant), fun E hE => ?_⟩
  have hEBranch : E ∉ branchBad := fun h => hE (Or.inl h)
  have hEZero : E ∉ algebraicZeroExceptional Q := fun h => hE (Or.inr h)
  obtain ⟨F, hF, hAgree⟩ := hContinuation E hEBranch
  have hBoundaryDet : L.stabilityDeterminant (F E) (F E) ≠ 0 := by
    apply nonzero_at_upper_boundary_of_polynomial Q
      (fun w => L.stabilityDeterminant (D.M w) (D.M w))
      (fun w => L.stabilityDeterminant (F w) (F w)) E hRelation
    · exact (analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K hF hF)).continuousAt
    · filter_upwards [hAgree] with w hw hPos
      rw [hw hPos]
    · intro hzero
      exact hEZero ⟨(E : ℂ), hzero, Complex.ofReal_re E⟩
  refine ⟨⟨F, hF, hAgree, L.stability_injective_of_determinant_ne_zero _ _ hBoundaryDet⟩, ?_⟩
  obtain ⟨δ, hδ, hStrip⟩ := algebraic_zero_free_vertical_strip_of_constant_nonzero Q hConstant
    (fun w => L.stabilityDeterminant (D.M w) (D.M w)) {w : ℂ | 0 < w.im}
    hRelation E hEZero
  exact ⟨δ, hδ, fun w hw hPos => hStrip w hPos hw⟩

end PolynomialWigner
