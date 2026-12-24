import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Basic

/-!
# Finitely many algebraic zeros: Proposition 2.5, Step 3

An irreducible polynomial relation for a branch that is nonzero at one point
cannot have identically zero constant coefficient in its dependent variable.
All zeros of the branch are therefore among the roots of one nonzero ordinary
polynomial. The finite real projections of those roots exclude a vertical strip
around every remaining real energy.

No existence of an algebraic relation, analytic continuation, branch points, or
pole control is asserted here. Those hypotheses remain separate from this exact
algebraic zero-set argument.
-/

noncomputable section
open Polynomial Set

namespace PolynomialWigner

section RingHom

variable {R K : Type*} [CommRing R] [Nontrivial R]
  [CommRing K] [IsDomain K]

/-- If an irreducible polynomial vanishes under a ring homomorphism that does
not kill its variable, its constant coefficient is nonzero. If that coefficient
were zero, `X` would divide the polynomial and its complementary factor would
be a unit, which cannot be killed by a homomorphism into a domain. -/
theorem irreducible_relation_constant_ne_zero
    (q : Polynomial R) (hq : Irreducible q) (φ : Polynomial R →+* K)
    (hRelation : φ q = 0) (hVariable : φ Polynomial.X ≠ 0) : q.coeff 0 ≠ 0 := by
  intro hConstant
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hConstant
  have hUnit : IsUnit r := (hq.isUnit_or_isUnit hr).resolve_left Polynomial.not_isUnit_X
  have hImageUnit : IsUnit (φ r) := hUnit.map φ
  have hProduct : φ Polynomial.X * φ r = 0 := by rw [← map_mul, ← hr, hRelation]
  exact hVariable ((mul_eq_zero.mp hProduct).resolve_right hImageUnit.ne_zero)

end RingHom

/-- `q(X,Y)=0` evaluated with independent variable `z` and dependent variable
`f z`; the outer polynomial variable is `Y`, and its coefficients are in `ℂ[X]`. -/
def AlgebraicRelationOn (q : Polynomial (Polynomial ℂ)) (f : ℂ → ℂ)
    (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, q.eval₂ (Polynomial.evalRingHom z) (f z) = 0

/-- Nonvanishing at one point supplies the nonvanishing constant coefficient;
it is a conclusion, not an extra hypothesis. -/
theorem algebraic_constant_ne_zero
    (q : Polynomial (Polynomial ℂ)) (hq : Irreducible q)
    (f : ℂ → ℂ) (Ω : Set ℂ) (hRelation : AlgebraicRelationOn q f Ω)
    (hNonzero : ∃ z ∈ Ω, f z ≠ 0) : q.coeff 0 ≠ 0 := by
  obtain ⟨z, hz, hf⟩ := hNonzero
  apply irreducible_relation_constant_ne_zero q hq
    (Polynomial.eval₂RingHom (Polynomial.evalRingHom z) (f z))
  · exact hRelation z hz
  · change Polynomial.eval₂ (Polynomial.evalRingHom z) (f z) Polynomial.X ≠ 0
    simpa only [Polynomial.eval₂_X] using hf

/-- Every branch zero is a root of the constant coefficient polynomial. -/
theorem algebraic_zero_isRoot_constant
    (q : Polynomial (Polynomial ℂ)) (f : ℂ → ℂ) (Ω : Set ℂ)
    (hRelation : AlgebraicRelationOn q f Ω) (z : ℂ) (hz : z ∈ Ω) (hf : f z = 0) :
    (q.coeff 0).IsRoot z := by
  have h := hRelation z hz
  rw [hf, Polynomial.eval₂_at_zero] at h
  exact h

/-- A branch satisfying a nonzero irreducible algebraic relation has only
finitely many zeros unless it is identically zero on its domain. -/
theorem finite_zeros_of_irreducible_relation
    (q : Polynomial (Polynomial ℂ)) (hq : Irreducible q)
    (f : ℂ → ℂ) (Ω : Set ℂ) (hRelation : AlgebraicRelationOn q f Ω)
    (hNonzero : ∃ z ∈ Ω, f z ≠ 0) : Set.Finite {z | z ∈ Ω ∧ f z = 0} := by
  apply (Polynomial.finite_setOf_isRoot (algebraic_constant_ne_zero q hq f Ω hRelation hNonzero)).subset
  intro z hz
  exact algebraic_zero_isRoot_constant q f Ω hRelation z hz.1 hz.2

/-- The global version requested in Proposition 2.5's algebraic nonvanishing step. -/
theorem finite_zeros_of_global_irreducible_relation
    (q : Polynomial (Polynomial ℂ)) (hq : Irreducible q)
    (f : ℂ → ℂ)
    (hRelation : ∀ z, q.eval₂ (Polynomial.evalRingHom z) (f z) = 0)
    (hNonzero : ∃ z, f z ≠ 0) : Set.Finite {z | f z = 0} := by
  simpa only [Set.mem_univ, true_and] using
    finite_zeros_of_irreducible_relation q hq f Set.univ (fun z _ => hRelation z)
      (by obtain ⟨z, hz⟩ := hNonzero; exact ⟨z, Set.mem_univ z, hz⟩)

/-- A concrete finite exceptional set on the real line: project all roots of
`q(X,0)` to their real parts. This may include more energies than necessary. -/
def algebraicZeroExceptional (q : Polynomial (Polynomial ℂ)) : Set ℝ :=
  Complex.re '' {z : ℂ | (q.coeff 0).IsRoot z}

theorem algebraicZeroExceptional_finite
    (q : Polynomial (Polynomial ℂ)) (hq : Irreducible q)
    (f : ℂ → ℂ) (Ω : Set ℂ) (hRelation : AlgebraicRelationOn q f Ω)
    (hNonzero : ∃ z ∈ Ω, f z ≠ 0) : (algebraicZeroExceptional q).Finite :=
  (Polynomial.finite_setOf_isRoot
    (algebraic_constant_ne_zero q hq f Ω hRelation hNonzero)).image Complex.re

/-- Every nonexceptional real energy has a positive-width vertical strip in
which the branch has no zeros. No continuity of the branch is needed here. -/
theorem algebraic_zero_free_vertical_strip
    (q : Polynomial (Polynomial ℂ)) (hq : Irreducible q)
    (f : ℂ → ℂ) (Ω : Set ℂ) (hRelation : AlgebraicRelationOn q f Ω)
    (hNonzero : ∃ z ∈ Ω, f z ≠ 0) (E : ℝ) (hE : E ∉ algebraicZeroExceptional q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Ω, |z.re - E| < δ → f z ≠ 0 := by
  have hFin := algebraicZeroExceptional_finite q hq f Ω hRelation hNonzero
  have hOpen : IsOpen (algebraicZeroExceptional q)ᶜ := hFin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen E hE
  refine ⟨δ, hδ, fun z hz hNear hZero => ?_⟩
  have hInBall : z.re ∈ Metric.ball E δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hNear
  have hOut := hBall hInBall
  exact hOut ⟨z, algebraic_zero_isRoot_constant q f Ω hRelation z hz hZero, rfl⟩

end PolynomialWigner
