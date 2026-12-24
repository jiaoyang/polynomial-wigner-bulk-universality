import PolynomialWigner.EntryPerturbation
import PolynomialWigner.EntryResolventJets

/-!
# Certified jets of actual generalized-resolvent observables

The Hermitian realization property proves invertibility for every complex
value of one off-diagonal entry. Thus the abstract mixed-derivative engine
applies to the actual evaluated pencil, rather than an assumed derivative
family. The resulting scalar jets can be used directly as atoms of the
polynomial/conjugate high-moment tests.
-/
noncomputable section
namespace PolynomialWigner

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- An actual two-resolvent word, with the marked regular observable retained. -/
def frozenTwoResolventExpression (zs zt : ℂ) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :
    ResolventExpression (Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) :=
  .mul (.mul (.inverse (L.evaluate zs (matricesFromEntries (replaceEntry a 0 y))))
    (.observable B)) (.inverse (L.evaluate zt (matricesFromEntries (replaceEntry a 0 y))))

/-- Every inverse occurring in the word is an actual inverse throughout the
real two-coordinate perturbation plane. -/
theorem frozenTwoResolventExpression_valid
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y (r,⟨(i,i),le_rfl⟩)).im = 0)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) (x t : ℝ) :
    ResolventExpression.valid₂
      (L.entryLinearPart (entryRealDirection a))
      (L.entryLinearPart (entryImaginaryDirection a)) x t
      (L.frozenTwoResolventExpression zs zt a y B) := by
  have h (z : ℂ) (hz : z.im ≠ 0) :
      IsUnit (L.evaluate z (matricesFromEntries (replaceEntry a 0 y)) -
        x • L.entryLinearPart (entryRealDirection a) -
        t • L.entryLinearPart (entryImaginaryDirection a)) := by
    have hu := L.evaluate_replaceEntry_isUnit p hL z hz a ha y hy (⟨x,t⟩ : ℂ)
    rw [L.evaluate_replaceEntry z a (⟨x,t⟩ : ℂ) y] at hu
    exact hu
  exact ⟨⟨h zs hs,trivial⟩,h zt ht⟩

/-- The actual bivariate derivative jet of a scalar two-resolvent observable.
All derivative identities follow from matrix inverse differentiation and the
product rule, and all invertibility follows from the realizing pencil. -/
def frozenTwoResolventJet
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y (r,⟨(i,i),le_rfl⟩)).im = 0)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) :
    BivariateSmoothJet :=
  (L.frozenTwoResolventExpression zs zt a y B).smoothJet
    (L.entryLinearPart (entryRealDirection a)) (L.entryLinearPart (entryImaginaryDirection a))
    (L.frozenTwoResolventExpression_valid p hL zs zt hs ht a ha y hy B) φ

/-- The certified jet evaluates to the original matrix-resolvent observable
at every replacement value, not merely at the center of expansion. -/
theorem frozenTwoResolventJet_value
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y (r,⟨(i,i),le_rfl⟩)).im = 0)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ) (x : ℂ) :
    (L.frozenTwoResolventJet p hL zs zt hs ht a ha y hy B φ).value (0,0) x.re x.im =
      φ ((L.evaluate zs (matricesFromEntries (replaceEntry a x y)))⁻¹ * B *
        (L.evaluate zt (matricesFromEntries (replaceEntry a x y)))⁻¹) := by
  rw [L.evaluate_replaceEntry zs a x y,L.evaluate_replaceEntry zt a x y]
  simp only [frozenTwoResolventJet,ResolventExpression.smoothJet,
    ResolventExpression.mixedDerivative,Function.iterate_zero,Function.id_def,
    frozenTwoResolventExpression,ResolventExpression.eval₂,
    Matrix.nonsing_inv_eq_ringInverse]

/-- Differentiating any number of real and imaginary entry coordinates
preserves the single marked regular observable in the two-resolvent word. -/
theorem frozenTwoResolvent_regularDegree (zs zt : ℂ) (a : EntryIndex k N)
    (y : OtherEntry a → ℂ)
    (B : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ) (q : ℕ × ℕ) :
    ResolventExpression.regularDegree
      (ResolventExpression.mixedDerivative (L.frozenTwoResolventExpression zs zt a y B)
        (L.entryLinearPart (entryRealDirection a))
        (L.entryLinearPart (entryImaginaryDirection a)) q) ≤ 1 := by
  exact (ResolventExpression.regularDegree_iterate_differentiate_le _ _ _).trans
    (ResolventExpression.regularDegree_iterate_differentiate_le _ _ _)

end Pencil
end PolynomialWigner
