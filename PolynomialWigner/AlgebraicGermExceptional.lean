import PolynomialWigner.GermDeterminant
import PolynomialWigner.AlgebraicExceptional

/-!
# Finite zero exceptional sets derived from analytic algebraicity

The polynomial relation and its nonzero constant coefficient are constructed
from an algebraic analytic germ that is nonzero at one point. The identity
theorem supplies the global relation. Thus no polynomial or exceptional-set
hypothesis is needed in the analytic conclusions below.
-/

noncomputable section
open scoped Topology
open Filter Polynomial
namespace PolynomialWigner

/-- A nonzero constant coefficient suffices for the finite-zero argument;
irreducibility of the bivariate relation is unnecessary. -/
theorem finite_zeros_of_relation_constant_nonzero (Q : ℂ[X][X])
    (hQ : Q.coeff 0 ≠ 0) (f : ℂ → ℂ) (s : Set ℂ)
    (hRelation : AlgebraicRelationOn Q f s) : Set.Finite {w | w ∈ s ∧ f w = 0} := by
  apply (Polynomial.finite_setOf_isRoot hQ).subset
  intro w hw
  exact algebraic_zero_isRoot_constant Q f s hRelation w hw.1 hw.2

/-- The exceptional real projections are finite for the relation constructed
using the nonzero algebraic germ. -/
theorem algebraicZeroExceptional_finite_of_constant_nonzero (Q : ℂ[X][X])
    (hQ : Q.coeff 0 ≠ 0) : (algebraicZeroExceptional Q).Finite :=
  (Polynomial.finite_setOf_isRoot hQ).image Complex.re

/-- Outside a finite set, a whole vertical strip is free of zeros. -/
theorem algebraic_zero_free_vertical_strip_of_constant_nonzero (Q : ℂ[X][X])
    (hQ : Q.coeff 0 ≠ 0) (f : ℂ → ℂ) (s : Set ℂ)
    (hRelation : AlgebraicRelationOn Q f s) (E : ℝ) (hE : E ∉ algebraicZeroExceptional Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, |w.re - E| < δ → f w ≠ 0 := by
  have hFin := algebraicZeroExceptional_finite_of_constant_nonzero Q hQ
  have hOpen : IsOpen (algebraicZeroExceptional Q)ᶜ := hFin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen E hE
  refine ⟨δ, hδ, fun w hw hNear hZero => ?_⟩
  have hInBall : w.re ∈ Metric.ball E δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hNear
  exact hBall hInBall ⟨w, algebraic_zero_isRoot_constant Q f s hRelation w hw hZero, rfl⟩

/-- An analytic function algebraic at one point and nonzero there has only
finitely many zeros on its connected analytic domain. -/
theorem analytic_algebraic_finite_zeros {s : Set ℂ} {z : ℂ}
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f s) (hs : IsPreconnected s) (hz : z ∈ s)
    (halg : IsAlgebraic (spectralGermField z)
      (MeromorphicGerm.ofFunction f (hf z hz).meromorphicAt)) (hne : f z ≠ 0) :
    Set.Finite {w | w ∈ s ∧ f w = 0} := by
  obtain ⟨Q, _, hQ, heq⟩ := analytic_algebraic_nonzero_polynomial_relation f (hf z hz) halg hne
  exact finite_zeros_of_relation_constant_nonzero Q hQ f s
    (bivariate_relation_on_connected Q hf hs hz heq)

/-- The finite exceptional real set is obtained from analytic algebraicity,
rather than being supplied as a regularity hypothesis. -/
theorem analytic_algebraic_zero_free_vertical_strips {s : Set ℂ} {z : ℂ}
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f s) (hs : IsPreconnected s) (hz : z ∈ s)
    (halg : IsAlgebraic (spectralGermField z)
      (MeromorphicGerm.ofFunction f (hf z hz).meromorphicAt)) (hne : f z ≠ 0) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, |w.re - E| < δ → f w ≠ 0 := by
  obtain ⟨Q, _, hQ, heq⟩ := analytic_algebraic_nonzero_polynomial_relation f (hf z hz) halg hne
  refine ⟨algebraicZeroExceptional Q, algebraicZeroExceptional_finite_of_constant_nonzero Q hQ,
    fun E hE => ?_⟩
  exact algebraic_zero_free_vertical_strip_of_constant_nonzero Q hQ f s
    (bivariate_relation_on_connected Q hf hs hz heq) E hE

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Invertibility of an analytic Dyson determinant can fail only over finitely
many real energies. This is the determinant part of Proposition 2.5 Step 3,
with its polynomial relations proved from the Dyson equation and stability. -/
theorem analytic_dyson_determinant_zero_free_vertical_strips {k d : ℕ}
    (L : Pencil k d) {s : Set ℂ} {z : ℂ} (M : ℂ → InternalMatrix d)
    (hM : AnalyticOnNhd ℂ M s) (hs : IsPreconnected s) (hz : z ∈ s)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) (hne : (M z).det ≠ 0) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, |w.re - E| < δ → (M w).det ≠ 0 := by
  apply analytic_algebraic_zero_free_vertical_strips (fun w => (M w).det)
    (fun w hw => analyticAt_matrix_det (hM w hw)) hs hz _ hne
  rw [← analyticMatrixGerm_det M (hM z hz)]
  exact analytic_dyson_determinant_algebraic L M (hM z hz) hDyson hStable


/-- The determinant exceptional-set conclusion with nonvanishing deduced
from the Dyson equation itself. -/
theorem analytic_dyson_determinant_exceptional_set {k d : ℕ}
    (L : Pencil k d) {s : Set ℂ} {z : ℂ} (M : ℂ → InternalMatrix d)
    (hM : AnalyticOnNhd ℂ M s) (hs : IsPreconnected s) (hz : z ∈ s)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ s, |w.re - E| < δ → (M w).det ≠ 0 :=
  analytic_dyson_determinant_zero_free_vertical_strips L M hM hs hz hDyson hStable
    (dyson_determinant_ne_zero_of_identity L z (M z) hDyson.self_of_nhds)

end PolynomialWigner
