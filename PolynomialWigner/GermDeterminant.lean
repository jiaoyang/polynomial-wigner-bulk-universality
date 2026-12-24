import PolynomialWigner.GermPolynomialRelations

/-! Determinants commute with passage to meromorphic germs. This yields
actual polynomial relations for determinants of stable analytic Dyson branches. -/

noncomputable section
open scoped Topology BigOperators
open Filter Polynomial
namespace PolynomialWigner

variable {n : Type*} [Fintype n] [DecidableEq n]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Determinants of analytic finite matrix paths are analytic. -/
theorem analyticAt_matrix_det {M : ℂ → Matrix n n ℂ} {z : ℂ}
    (hM : AnalyticAt ℂ M z) : AnalyticAt ℂ (fun w => (M w).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_prod
  intro i _
  exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hM (σ i)) i

/-- Matrix determinants commute with taking punctured germs. -/
theorem matrixGerm_det {α : Type*} (l : Filter α) (M : α → Matrix n n ℂ) :
    (matrixGerm l M).det = Germ.ofFun (fun w => (M w).det) := by
  let N : Matrix n n (α → ℂ) := fun i j w => M w i j
  have hp : N.det = fun w => (M w).det := by
    funext w
    exact (Pi.evalRingHom (fun _ : α => ℂ) w).map_det N
  calc
    (matrixGerm l M).det = (Germ.coeRingHom l) N.det :=
      ((Germ.coeRingHom l).map_det N).symm
    _ = Germ.ofFun (fun w => (M w).det) := congrArg (Germ.coeRingHom l) hp

/-- A determinant in the field of analytic matrix germs is the germ of the
actual analytic determinant. -/
theorem analyticMatrixGerm_det {d : ℕ} {z : ℂ}
    (M : ℂ → InternalMatrix d) (hM : AnalyticAt ℂ M z) :
    (analyticMatrixGerm M hM).det = MeromorphicGerm.ofFunction
      (fun w => (M w).det) (analyticAt_matrix_det hM).meromorphicAt := by
  apply Subtype.ext
  change (meromorphicGermSubring z).subtype (analyticMatrixGerm M hM).det =
    Germ.ofFun (fun w => (M w).det)
  rw [RingHom.map_det]
  exact matrixGerm_det (𝓝[≠] z) M

/-- A polynomial Dyson equation already forces its matrix to be invertible. -/
theorem dyson_determinant_ne_zero_of_identity {k d : ℕ} (L : Pencil k d)
    (z : ℂ) (M : InternalMatrix d)
    (hDyson : (L.constant z - L.variance M) * M = 1) : M.det ≠ 0 := by
  apply right_ne_zero_of_mul_eq_one (a := (L.constant z - L.variance M).det)
  simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hDyson

/-- Nonvanishing at the base point supplies a nonzero constant coefficient
for an actual polynomial relation satisfied by the Dyson determinant. -/
theorem analytic_dyson_determinant_polynomial_relation {k d : ℕ}
    (L : Pencil k d) {z : ℂ} (M : ℂ → InternalMatrix d) (hM : AnalyticAt ℂ M z)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) (hne : (M z).det ≠ 0) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (M w).det = 0 := by
  apply analytic_algebraic_nonzero_polynomial_relation (fun w => (M w).det)
    (analyticAt_matrix_det hM) _ hne
  rw [← analyticMatrixGerm_det M hM]
  exact analytic_dyson_determinant_algebraic L M hM hDyson hStable

/-- A nonzero determinant relation propagates to any connected analytic domain. -/
theorem analytic_dyson_determinant_polynomial_relation_on {k d : ℕ}
    (L : Pencil k d) {s : Set ℂ} {z : ℂ} (M : ℂ → InternalMatrix d)
    (hM : AnalyticOnNhd ℂ M s) (hs : IsPreconnected s) (hz : z ∈ s)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) (hne : (M z).det ≠ 0) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
      ∀ w ∈ s, Q.eval₂ (Polynomial.evalRingHom w) (M w).det = 0 := by
  obtain ⟨Q, hQ, hc, heq⟩ := analytic_dyson_determinant_polynomial_relation L M (hM z hz)
    hDyson hStable hne
  exact ⟨Q, hQ, hc, bivariate_relation_on_connected Q
    (fun w hw => analyticAt_matrix_det (hM w hw)) hs hz heq⟩

end PolynomialWigner
