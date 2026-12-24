import PolynomialWigner.MinimalSchurL2
import PolynomialWigner.MinimalPhysicalFock
import PolynomialWigner.SchurHighImaginary

/-! The actual finite-matrix Schur background and its Fock limit are traces of
the same fixed matrix of free polynomials. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The fixed background polynomial in the canonical internal numbering. -/
def minimalNumberedBackgroundPolynomial (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    Matrix (Fin (Fintype.card κ+1)) (Fin (Fintype.card κ+1)) (NCPolynomial k) :=
  (minimalSchurBackgroundPolynomial p b₀ hb hr B).submatrix
    (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm

theorem minimalNumberedBackgroundPolynomial_eval
    (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    {N : ℕ} (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    evalPolynomialMatrix (minimalNumberedBackgroundPolynomial p b₀ hb hr B) X=
      minimalSchurBackground p b₀ hb hr B X := by
  have he := minimalSchurBackgroundPolynomial_eval p b₀ hb hr B X
  ext a b
  have hh := congrArg (fun A => A ((distinguishedIndexEquiv κ).symm a.1)
    ((distinguishedIndexEquiv κ).symm b.1) a.2 b.2) he
  exact hh

/-- Actual normalized diagonal blocks equal the normalized traces of these
fixed polynomial entries. -/
theorem minimalBackgroundMean_entry_eq_trace
    (p : NCPolynomial k) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    {N : ℕ} (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (a b : Fin (Fintype.card κ+1)) :
    blockVectorMean (fun i=>physicalBlocks (minimalSchurBackground p b₀ hb hr B X) i i) a b=
      ((N+1:ℕ):ℂ)⁻¹*Matrix.trace
        (evalMatrix (minimalNumberedBackgroundPolynomial p b₀ hb hr B a b) X) := by
  rw [←minimalNumberedBackgroundPolynomial_eval p b₀ hb hr B X]
  simp only [blockVectorMean,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
    physicalBlocks_apply,evalPolynomialMatrix,Matrix.trace,Matrix.diag_apply]

/-- The concrete physical Dyson limit is the vacuum expectation of exactly
the same numbered background polynomial. -/
theorem minimalFockLimit_entry_eq_background
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (a b : Fin (Fintype.card κ+1)) :
    (minimalFockSchurRealization p hp b₀ hN hb hr ho hs B).limit a b=
      Fock.expectation (evalStarAlgebra
        (minimalNumberedBackgroundPolynomial p b₀ hb hr B a b) Fock.semicircular) := by
  have he := minimalSchurBackgroundPolynomial_eval p b₀ hb hr B (Fock.semicircular (k:=k))
  apply congrArg Fock.expectation
  exact (congrArg (fun A=>A ((distinguishedIndexEquiv κ).symm a)
    ((distinguishedIndexEquiv κ).symm b)) he).symm

end PolynomialWigner
