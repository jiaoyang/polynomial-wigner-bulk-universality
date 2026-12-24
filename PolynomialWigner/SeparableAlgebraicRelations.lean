import PolynomialWigner.AlgebraicRelations
import Mathlib.FieldTheory.Separable

/-! A normalized minimal polynomial provides a bivariate equation that is
simple at the given algebraic germ. This constructs the nonzero derivative
input to algebraic branch continuation. -/

noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace PolynomialWigner

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [CharZero F]

/-- Clearing the coefficients of a separable minimal polynomial preserves
its nonvanishing derivative at the algebraic element. -/
theorem exists_bivariate_relation_simple (t x : F)
    (hx : IsAlgebraic (IntermediateField.adjoin K {t}) x) :
    ∃ Q : K[X][X], Q ≠ 0 ∧
      Q.eval₂ (aeval t).toRingHom x = 0 ∧
      Q.derivative.eval₂ (aeval t).toRingHom x ≠ 0 := by
  let A := Algebra.adjoin K ({t} : Set F)
  let L := IntermediateField.adjoin K ({t} : Set F)
  let p := minpoly L x
  let q := IsLocalization.integerNormalization (nonZeroDivisors A) p
  have hp : p.Separable := (minpoly.irreducible hx.isIntegral).separable
  have hpDeriv : aeval x p.derivative ≠ 0 := hp.aeval_derivative_ne_zero (minpoly.aeval L x)
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors A) p
  have hDerivMap : q.derivative.map (algebraMap A L) = (b : A) • p.derivative := by
    rw [← Polynomial.derivative_map, hb, Polynomial.derivative_smul]
  have hDeriv : aeval x q.derivative ≠ 0 := by
    rw [← aeval_map_algebraMap L, hDerivMap]
    simpa [Algebra.smul_def, Polynomial.algebraMap_apply] using
      mul_ne_zero (show algebraMap A F (b : A) ≠ 0 from
        fun h => (nonZeroDivisors.coe_ne_zero b) (Subtype.val_injective h)) hpDeriv
  have hqx : aeval x q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors A) p (minpoly.aeval L x)
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (polynomialAdjoinEvaluation (K := K) t)
    (polynomialAdjoinEvaluation_surjective t) q
  have hcomp : (algebraMap A F).comp (polynomialAdjoinEvaluation (K := K) t) =
      (aeval t).toRingHom := by
    apply RingHom.ext
    intro p
    rfl
  have hSimple : Q.derivative.eval₂ (aeval t).toRingHom x ≠ 0 := by
    rw [← hQ, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hDeriv
    exact hDeriv
  refine ⟨Q, ?_, ?_, hSimple⟩
  · intro hz
    apply hSimple
    rw [hz]
    simp
  · rw [← hQ, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] at hqx
    exact hqx


omit [CharZero F] in
/-- Polynomial expressions in an algebraic element and the spectral
coordinate remain algebraic over the rational-coordinate field. -/
theorem isAlgebraic_bivariate_eval (t x : F)
    (hx : IsAlgebraic (IntermediateField.adjoin K {t}) x) (Q : K[X][X]) :
    IsAlgebraic (IntermediateField.adjoin K {t}) (Q.eval₂ (aeval t).toRingHom x) := by
  let L := IntermediateField.adjoin K ({t} : Set F)
  let tL : L := ⟨t, IntermediateField.subset_adjoin K _ (by simp)⟩
  have hCoeff : ∀ p : K[X], IsIntegral L (aeval t p) := by
    intro p
    have heq : aeval t p = algebraMap L F (aeval tL p) :=
      aeval_algHom_apply L.val tL p
    rw [heq]
    exact isIntegral_algebraMap
  have hIntegral : IsIntegral L (Q.eval₂ (aeval t).toRingHom x) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval₂_add] using hp.add hq
    | monomial n p =>
        simpa only [Polynomial.eval₂_monomial] using (hCoeff p).mul (hx.isIntegral.pow n)
  exact hIntegral.isAlgebraic

end PolynomialWigner
