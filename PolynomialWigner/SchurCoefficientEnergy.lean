import PolynomialWigner.SchurUniformConcentration
import PolynomialWigner.HilbertSchmidt

/-! The random quadratic coefficient norm in the Schur concentration estimate
is controlled by the actual minor resolvent Hilbert--Schmidt energy, with a
constant depending only on the fixed linearization. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Frobenius submultiplicativity in norm-instance-independent energy form. -/
theorem entryEnergy_mul_le_product (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    entryEnergy (A*B) ≤ entryEnergy A * entryEnergy B := by
  letI := Matrix.frobeniusNormedAddCommGroup (α := ℂ) (m := l) (n := m)
  letI := Matrix.frobeniusNormedAddCommGroup (α := ℂ) (m := m) (n := n)
  letI := Matrix.frobeniusNormedAddCommGroup (α := ℂ) (m := l) (n := n)
  have hh := pow_le_pow_left₀ (norm_nonneg (A*B)) (Matrix.frobenius_norm_mul A B) 2
  simpa only [← rectangularHS_eq_frobenius,mul_pow,rectangularHS_sq] using hh

theorem norm_entry_sq_le_energy (A : Matrix m n ℂ) (i : m) (j : n) :
    ‖A i j‖ ^ 2 ≤ entryEnergy A :=
  (Finset.single_le_sum (fun b _ => sq_nonneg ‖A i b‖) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg ‖A a b‖)) (Finset.mem_univ i))

variable {k d N : ℕ}

/-- A constant determined entirely by the fixed pencil coefficients. -/
def Pencil.schurCoefficientEnergyConstant (L : Pencil k d) : ℝ :=
  (∑ r, entryEnergy (L.K r)) ^ 2

theorem Pencil.schurCoefficientEnergyConstant_nonneg (L : Pencil k d) :
    0 ≤ L.schurCoefficientEnergyConstant := sq_nonneg _

/-- The exact scalar quadratic coefficient matrix has no physical-dimension
loss relative to the full minor Hilbert--Schmidt energy. -/
theorem Pencil.minorQuadraticCoefficient_energy_le (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (α γ : Fin (d+1)) :
    coefficientSquareSum (L.minorQuadraticCoefficient Q α γ) ≤
      L.schurCoefficientEnergyConstant * ∑ j, ∑ l, entryEnergy (Q j l) := by
  have hp (r s : Fin k) (j l : Fin N) :
      ‖(L.K r * Q j l * L.K s) α γ‖ ^ 2 ≤
        entryEnergy (L.K r) * entryEnergy (Q j l) * entryEnergy (L.K s) := by
    exact (norm_entry_sq_le_energy _ α γ).trans
      ((entryEnergy_mul_le_product _ _).trans
        (mul_le_mul_of_nonneg_right (entryEnergy_mul_le_product _ _) (entryEnergy_nonneg _)))
  simp only [coefficientSquareSum,Pencil.minorQuadraticCoefficient,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ r, ∑ j, ∑ s, ∑ l,
        entryEnergy (L.K r) * entryEnergy (Q j l) * entryEnergy (L.K s) := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro s _
      exact Finset.sum_le_sum (fun l _ => hp r s j l)
    _ = (∑ r, entryEnergy (L.K r)) * (∑ j, ∑ l, entryEnergy (Q j l)) *
        (∑ s, entryEnergy (L.K s)) := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum]
      simp_rw [← Finset.sum_mul,← Finset.mul_sum]
      rw [← Finset.sum_mul]
    _ = _ := by unfold Pencil.schurCoefficientEnergyConstant; ring

namespace WignerInput
open MeasureTheory
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The random energy appearing in the proved Schur concentration event is
bounded by the actual minor resolvent energy with a fixed pencil constant. -/
theorem minorSelfEnergyCoefficientEnergy_le (L : Pencil k d) (z : ℂ)
    (i : Fin (N+1)) (α γ : Fin (d+1)) (ω : Ω) :
    W.minorSelfEnergyCoefficientEnergy L z i α γ ω ≤
      L.schurCoefficientEnergyConstant * ∑ j, ∑ l,
        entryEnergy (L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i) j l) :=
  L.minorQuadraticCoefficient_energy_le _ α γ

end WignerInput
end PolynomialWigner
