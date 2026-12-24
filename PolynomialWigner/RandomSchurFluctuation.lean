import PolynomialWigner.SchurSelfEnergy
import PolynomialWigner.WignerRowConditioning
import PolynomialWigner.RandomQuadraticVariance

/-! An actual finite-N bound for the random Schur fluctuation. The input
minor is frozen using its proved independence from the whole row. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
local instance randomSchurMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
variable {k d N : ℕ}

theorem Pencil.measurable_minorQuadraticCoefficient (L : Pencil k d) (α γ : Fin (d+1)) :
    Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) =>
      L.minorQuadraticCoefficient Q α γ) := by
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  unfold Pencil.minorQuadraticCoefficient
  simp only [Matrix.mul_apply]
  apply Finset.measurable_sum
  intro u _
  apply Measurable.mul_const
  apply Finset.measurable_sum
  intro v _
  have hm : Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => Q a.2 b.2 v u) := by
    have h1 : Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => Q a.2) :=
      measurable_pi_apply _
    have h2 : Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => Q a.2 b.2) :=
      (measurable_pi_apply _).comp h1
    have h3 : Measurable (fun Q : Matrix (Fin N) (Fin N) (InternalMatrix d) => Q a.2 b.2 v) :=
      (measurable_pi_apply _).comp h2
    exact (measurable_pi_apply _).comp h3
  exact hm.const_mul _

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The error between the actual minor contraction and its frozen mean. -/
def minorSelfEnergyFluctuation (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (ω : Ω) :
    InternalMatrix d :=
  L.minorSelfEnergy z (fun r => W.X (N+1) r ω) i -
    (((N+1 : ℕ) : ℂ)⁻¹) • L.variance
      (∑ j, L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i) j j)

theorem minorSelfEnergyFluctuation_entry (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (ω : Ω) (α γ : Fin (d+1)) :
    W.minorSelfEnergyFluctuation L z i ω α γ =
      quadraticKernel (((N+1 : ℕ) : ℝ)⁻¹) (fun a => W.offDiagonalRow i a ω)
        (L.minorQuadraticCoefficient
          (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ) := by
  letI : LinearOrder (Fin k × Fin N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [quadraticKernel_eq_centered (W.offDiagonalRow i) _ (W.offDiagonalRow_variance i)]
  exact W.frozenMinorSelfEnergy_centered L i _ ω α γ

theorem measurable_actual_inputMinor (i : Fin (N+1)) :
    Measurable (fun ω => inputMinor (fun r => W.X (N+1) r ω) i) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro l
  exact W.measurable_entry _ _ _ _

/-- Correct-scale nonnegative second-moment estimate for the actual random
Schur fluctuation. It needs no independent-resolvent hypothesis. -/
theorem minorSelfEnergyFluctuation_second_moment (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (α γ : Fin (d+1)) :
    (∫⁻ ω, ENNReal.ofReal (‖W.minorSelfEnergyFluctuation L z i ω α γ‖ ^ 2) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (3 * W.quadraticVarianceConstant *
        (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 * coefficientSquareSum
          (L.minorQuadraticCoefficient
            (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ)) ∂μ := by
  letI : LinearOrder (Fin k × Fin N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let A := fun ω => L.minorQuadraticCoefficient
    (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ
  have hA : Measurable A := (L.measurable_minorQuadraticCoefficient α γ).comp
    ((L.measurable_physicalResolvent z).comp (W.measurable_actual_inputMinor i))
  have hiA : IndepFun (fun ω a => W.offDiagonalRow i a ω) A μ :=
    (W.independent_row_minor_resolvent L z i).comp measurable_id
      (L.measurable_minorQuadraticCoefficient α γ)
  have h := independent_random_quadratic_lintegral_bound (W.offDiagonalRow i)
    (fun a => W.measurable_entry _ _ _ _) (fun a => W.moment_integrable _ _ _ _ 2)
    (fun a => W.moment_integrable _ _ _ _ 4) (W.independent_offDiagonalRow i)
    (fun a => W.centered _ _ _ _) _ _ W.quadraticVarianceConstant_ge_one
    (W.offDiagonalRow_variance i) (W.offDiagonalRow_fourth_moment i) A hA hiA
  simpa only [W.minorSelfEnergyFluctuation_entry] using h

/-- A finite-N probability bound for the actual Schur fluctuation. -/
theorem minorSelfEnergyFluctuation_tail (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (α γ : Fin (d+1)) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ 2) * μ {ω | t ≤ ‖W.minorSelfEnergyFluctuation L z i ω α γ‖} ≤
      ∫⁻ ω, ENNReal.ofReal (3 * W.quadraticVarianceConstant *
        (((N+1 : ℕ) : ℝ)⁻¹) ^ 2 * coefficientSquareSum
          (L.minorQuadraticCoefficient
            (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ)) ∂μ := by
  letI : LinearOrder (Fin k × Fin N) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let A := fun ω => L.minorQuadraticCoefficient
    (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) α γ
  have hA : Measurable A := (L.measurable_minorQuadraticCoefficient α γ).comp
    ((L.measurable_physicalResolvent z).comp (W.measurable_actual_inputMinor i))
  have hiA : IndepFun (fun ω a => W.offDiagonalRow i a ω) A μ :=
    (W.independent_row_minor_resolvent L z i).comp measurable_id
      (L.measurable_minorQuadraticCoefficient α γ)
  have h := independent_random_quadratic_tail (W.offDiagonalRow i)
    (fun a => W.measurable_entry _ _ _ _) (fun a => W.moment_integrable _ _ _ _ 2)
    (fun a => W.moment_integrable _ _ _ _ 4) (W.independent_offDiagonalRow i)
    (fun a => W.centered _ _ _ _) _ _ W.quadraticVarianceConstant_ge_one
    (W.offDiagonalRow_variance i) (W.offDiagonalRow_fourth_moment i) A hA hiA ht
  simpa only [W.minorSelfEnergyFluctuation_entry] using h

end WignerInput
end PolynomialWigner
