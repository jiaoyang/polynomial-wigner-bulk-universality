import PolynomialWigner.AlgebraicBranchContinuation
import PolynomialWigner.SeparableAlgebraicRelations

/-!
# Finite boundary singularities of analytic algebraic branches

Starting with one algebraic germ, separability constructs a simple polynomial
relation. Its partial derivative is algebraic and nonzero as a germ, hence
satisfies a second relation with nonzero constant coefficient. Cauchy's bound,
compactness, the analytic implicit-function theorem, and uniqueness then give
analytic continuation through every real energy outside a finite set.
-/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace PolynomialWigner

/-- Evaluation in the meromorphic germ field agrees with evaluating actual
representatives and then passing to germs. -/
theorem MeromorphicGerm.bivariate_eval_ofFunction {z : ℂ} (Q : ℂ[X][X])
    (f : ℂ → ℂ) (hf : MeromorphicAt f z)
    (hQf : MeromorphicAt (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) z) :
    Q.eval₂ (aeval (MeromorphicGerm.coordinate z)).toRingHom (MeromorphicGerm.ofFunction f hf) =
      MeromorphicGerm.ofFunction (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) hQf := by
  apply Subtype.ext
  exact MeromorphicGerm.coe_bivariate_eval Q f hf

/-- Algebraicity at one upper-half-plane point implies analytic continuation
through all but finitely many real energies. Polynomial equations, simple-root
conditions, boundary limits, and the finite exceptional set are conclusions. -/
theorem analytic_algebraic_branch_finite_exceptional_set
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f {w : ℂ | 0 < w.im})
    (z : ℂ) (hz : 0 < z.im)
    (halg : IsAlgebraic (spectralGermField z)
      (MeromorphicGerm.ofFunction f (hf z hz).meromorphicAt)) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g E ∧
        ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → f w = g w := by
  letI : CharZero (MeromorphicGerm z) := Algebra.charZero_of_charZero ℂ (MeromorphicGerm z)
  let x := MeromorphicGerm.ofFunction f (hf z hz).meromorphicAt
  let t := MeromorphicGerm.coordinate z
  obtain ⟨Q, hQ, hRoot, hSimple⟩ := exists_bivariate_relation_simple t x halg
  let v : ℂ → ℂ := fun w => Q.derivative.eval₂ (Polynomial.evalRingHom w) (f w)
  have hv : AnalyticOnNhd ℂ v {w : ℂ | 0 < w.im} :=
    fun w hw => analyticAt_bivariate_eval Q.derivative (hf w hw)
  have hEval : Q.derivative.eval₂ (aeval t).toRingHom x =
      MeromorphicGerm.ofFunction v (hv z hz).meromorphicAt :=
    MeromorphicGerm.bivariate_eval_ofFunction Q.derivative f (hf z hz).meromorphicAt
      (hv z hz).meromorphicAt
  have hvAlg : IsAlgebraic (spectralGermField z)
      (MeromorphicGerm.ofFunction v (hv z hz).meromorphicAt) := by
    rw [← hEval]
    exact isAlgebraic_bivariate_eval t x halg Q.derivative
  have hvNonzero : MeromorphicGerm.ofFunction v (hv z hz).meromorphicAt ≠ 0 := by
    rw [← hEval]
    exact hSimple
  obtain ⟨R, _, hRConstant, hRRoot⟩ := exists_bivariate_relation_nonzero_constant t
    (MeromorphicGerm.ofFunction v (hv z hz).meromorphicAt) hvAlg hvNonzero
  have hR : R.coeff 0 ≠ 0 := by
    intro hzero
    exact hRConstant (by rw [hzero]; exact map_zero _)
  have hQNear : ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0 :=
    MeromorphicGerm.bivariate_relation_eventually Q f (hf z hz).meromorphicAt
      (hf z hz).continuousAt hRoot
  have hRNear : ∀ᶠ w in 𝓝 z, R.eval₂ (Polynomial.evalRingHom w) (v w) = 0 :=
    MeromorphicGerm.bivariate_relation_eventually R v (hv z hz).meromorphicAt
      (hv z hz).continuousAt hRRoot
  have hConnected : IsPreconnected {w : ℂ | 0 < w.im} :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected
  exact algebraic_branch_continuation_off_finite_set_of_relations Q R hQ hR f hf
    (bivariate_relation_on_connected Q hf hConnected hz hQNear)
    (bivariate_relation_on_connected R hv hConnected hz hRNear)

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Every coordinate of a holomorphic matrix Dyson solution with one stable
point admits analytic boundary continuation outside a finite exceptional set. -/
theorem upper_dyson_entry_finite_boundary_exceptional_set {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (hHol : UpperHolomorphic D) (z : ℂ) (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) (i j : Fin (d + 1)) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g E ∧
        ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → D.M w i j = g w := by
  have hM := hHol.analyticOnNhd z hz
  have hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (D.M w)) * D.M w = 1 := by
    have hPos : ∀ᶠ w in 𝓝 z, 0 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [hPos] with w hw
    rw [← D.dyson w (ne_of_gt hw)]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w (ne_of_gt hw)))
  exact analytic_algebraic_branch_finite_exceptional_set (fun w => D.M w i j)
    (fun w hw => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hHol.analyticOnNhd w hw) i) j)
    z hz (analytic_dyson_entries_algebraic L D.M hM hDyson hStable i j)


/-- Combining the finitely many coordinate exceptional sets gives actual
matrix-valued analytic continuation at every other real energy. -/
theorem upper_dyson_finite_boundary_exceptional_set {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (hHol : UpperHolomorphic D) (z : ℂ) (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F E ∧
        ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → D.M w = F w := by
  have hEntry := fun ij : Fin (d + 1) × Fin (d + 1) =>
    upper_dyson_entry_finite_boundary_exceptional_set D hHol z hz hStable ij.1 ij.2
  choose exceptional hFinite hContinuation using hEntry
  refine ⟨⋃ ij, exceptional ij, Set.finite_iUnion hFinite, fun E hE => ?_⟩
  have hEach : ∀ ij, E ∉ exceptional ij :=
    fun ij h => hE (Set.mem_iUnion.mpr ⟨ij, h⟩)
  choose f hfAnalytic hfAgree using fun ij => hContinuation ij E (hEach ij)
  let F : ℂ → InternalMatrix d := fun w i j => f (i, j) w
  have hAnalytic : AnalyticAt ℂ F E :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => hfAnalytic (i, j)
  refine ⟨F, hAnalytic, ?_⟩
  filter_upwards [eventually_all.mpr hfAgree] with w hw hUpper
  ext i j
  exact hw (i, j) hUpper

/-- One regular energy is enough to construct the finite set of possible
boundary singularities of the physical holomorphic Dyson branch. -/
theorem conditionR_finite_boundary_exceptional_set {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E₀ : ℝ) (hR : ConditionR D E₀) (hHol : UpperHolomorphic D) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F E ∧
        ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → D.M w = F w := by
  obtain ⟨z, hz, hStable⟩ := conditionR_exists_upper_stable_point D E₀ hR
  exact upper_dyson_finite_boundary_exceptional_set D hHol z hz hStable

end PolynomialWigner
