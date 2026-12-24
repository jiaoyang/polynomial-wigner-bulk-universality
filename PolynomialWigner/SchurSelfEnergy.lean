import PolynomialWigner.SchurMinor
import PolynomialWigner.WignerQuadraticVariance

/-! Exact scalar coefficients and self-energy averages in the Schur equation.
The frozen minor contraction is the actual row quadratic form. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
variable {k d N : ℕ}

/-- Coefficient matrix of one internal entry of the row--minor contraction. -/
def Pencil.minorQuadraticCoefficient (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (α β : Fin (d+1)) :
    Matrix (Fin k × Fin N) (Fin k × Fin N) ℂ :=
  fun a b => (L.K a.1 * Q a.2 b.2 * L.K b.1) α β

private theorem sum_four_reorder {I J K T R : Type*}
    [Fintype I] [Fintype J] [Fintype K] [Fintype T] [AddCommMonoid R]
    (f : I → J → K → T → R) :
    (∑ i, ∑ j, ∑ k, ∑ t, f i j k t) = ∑ t, ∑ i, ∑ k, ∑ j, f i j k t := by
  calc
    _ = ∑ i, ∑ j, ∑ t, ∑ k, f i j k t := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ t, ∑ j, ∑ k, f i j k t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ t, ∑ i, ∑ j, ∑ k, f i j k t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

/-- The coefficient trace is exactly the variance operator applied to the
sum of minor diagonal blocks. -/
theorem Pencil.minorQuadraticCoefficient_trace (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (α β : Fin (d+1)) :
    Matrix.trace (L.minorQuadraticCoefficient Q α β) =
      L.variance (∑ j, Q j j) α β := by
  simp only [Matrix.trace, Matrix.diag_apply, Pencil.minorQuadraticCoefficient,
    Fintype.sum_prod_type, Pencil.variance, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A frozen minor contraction built from the original Wigner entries. -/
def frozenMinorSelfEnergy (L : Pencil k d) (i : Fin (N+1))
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (ω : Ω) : InternalMatrix d :=
  minorQuadraticForm (L.physicalRandomPart (fun r => W.X (N+1) r ω)) Q i

/-- Every scalar entry is exactly the quadratic form in the independent row. -/
theorem frozenMinorSelfEnergy_entry (L : Pencil k d) (i : Fin (N+1))
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (ω : Ω) (α γ : Fin (d+1)) :
    W.frozenMinorSelfEnergy L i Q ω α γ =
      ∑ a, ∑ b, L.minorQuadraticCoefficient Q α γ a b *
        (W.offDiagonalRow i a ω * star (W.offDiagonalRow i b ω)) := by
  unfold frozenMinorSelfEnergy minorQuadraticForm Pencil.physicalRandomPart
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_four_reorder]
  simp only [Fintype.sum_prod_type, Pencil.minorQuadraticCoefficient, offDiagonalRow]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro l _
  rw [W.entry_eq_star_transpose (N+1) s ω (i.succAbove l) i]
  ring

/-- Freezing the minor, the expected self-energy is the exact variance
operator on its normalized block trace. -/
theorem frozenMinorSelfEnergy_mean (L : Pencil k d) (i : Fin (N+1))
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (α γ : Fin (d+1)) :
    (∫ ω, W.frozenMinorSelfEnergy L i Q ω α γ ∂μ) =
      (((N+1 : ℕ) : ℂ)⁻¹) * L.variance (∑ j, Q j j) α γ := by
  simp_rw [W.frozenMinorSelfEnergy_entry]
  rw [W.offDiagonalRow_quadratic_mean, L.minorQuadraticCoefficient_trace]

/-- The fluctuation in the matrix Schur equation is exactly the centered
quadratic form whose concentration was proved. -/
theorem frozenMinorSelfEnergy_centered (L : Pencil k d) (i : Fin (N+1))
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (ω : Ω) (α γ : Fin (d+1)) :
    W.frozenMinorSelfEnergy L i Q ω α γ -
      (((N+1 : ℕ) : ℂ)⁻¹) * L.variance (∑ j, Q j j) α γ =
        centeredQuadraticForm (μ := μ) (W.offDiagonalRow i)
          (L.minorQuadraticCoefficient Q α γ) ω := by
  rw [W.frozenMinorSelfEnergy_entry, centeredQuadraticForm]
  congr 1
  simp_rw [W.offDiagonalRow_variance]
  rw [← L.minorQuadraticCoefficient_trace]
  simp [Matrix.trace, Finset.mul_sum, mul_comm]

/-- The actual random minor can be substituted pointwise; its independence
from the row is proved separately in WignerRowConditioning. -/
theorem minorSelfEnergy_eq_frozen (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) (ω : Ω) :
    L.minorSelfEnergy z (fun r => W.X (N+1) r ω) i =
      W.frozenMinorSelfEnergy L i
        (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) ω := rfl

end WignerInput
end PolynomialWigner
