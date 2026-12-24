import PolynomialWigner.FreeGaussValuation
import PolynomialWigner.ValuativeAlgebraicity

/-! Scalar rigidity of coefficients of actual free-polynomial intertwiners.
A valued-field Gauss calculation and the proved valuation-ring separation
criterion replace the algebraic-curve/continuant argument for the actual
families needed in free Bertini. -/
noncomputable section
namespace PolynomialWigner.FreeField
variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k : ℕ}

/-- Every coefficient of a polynomial intertwined with a scalar-coefficient
polynomial lies in every valuation subring containing the base field. -/
theorem intertwiner_coefficient_mem_valuationSubring
    (p q a : FreeAlgebra K (Fin k)) (ha : a≠0) (h : p*a=a*q)
    (hp : ∀w : List (Fin k),∃c:F,algebraMap F K c=freeCoefficients p w)
    (V : ValuationSubring K) (hV : ∀c:F,algebraMap F K c∈V)
    (w : List (Fin k)) : freeCoefficients q w∈V := by
  apply (V.valuation_le_one_iff _).mp
  apply coefficient_value_le_of_intertwine V.valuation p q a ha h 1
  intro u
  obtain ⟨c,hc⟩ := hp u
  rw [←hc]
  exact (V.valuation_le_one_iff _).mpr (hV c)

/-- A literal polynomial intertwiner forces target coefficients algebraic
over the original coefficient field. -/
theorem intertwiner_coefficients_isAlgebraic
    (p q a : FreeAlgebra K (Fin k)) (ha : a≠0) (h : p*a=a*q)
    (hp : ∀w : List (Fin k),∃c:F,algebraMap F K c=freeCoefficients p w)
    (w : List (Fin k)) : IsAlgebraic F (freeCoefficients q w) := by
  apply isAlgebraic_of_mem_all_valuationSubrings
  intro V hV
  exact intertwiner_coefficient_mem_valuationSubring p q a ha h hp V hV w

/-- Over an algebraically closed base, every target coefficient is an actual
base-field scalar. This applies in particular to the field of coefficient
germs of a bounded-degree complex factor family. -/
theorem intertwiner_coefficients_scalar [IsAlgClosed F]
    (p q a : FreeAlgebra K (Fin k)) (ha : a≠0) (h : p*a=a*q)
    (hp : ∀w : List (Fin k),∃c:F,algebraMap F K c=freeCoefficients p w)
    (w : List (Fin k)) : ∃c:F,algebraMap F K c=freeCoefficients q w := by
  apply exists_scalar_of_mem_all_valuationSubrings
  intro V hV
  exact intertwiner_coefficient_mem_valuationSubring p q a ha h hp V hV w

end PolynomialWigner.FreeField
