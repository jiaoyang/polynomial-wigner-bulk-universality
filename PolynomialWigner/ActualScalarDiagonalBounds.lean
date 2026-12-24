import PolynomialWigner.ScalarCovarianceChannels
import PolynomialWigner.ScalarDiagonalBounds

/-! The original Wigner diagonal profile gives the N⁻¹ scalar correction
bound, with a constant chosen before the physical dimension. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem diagonalVarianceCorrection_uniform_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ N, 0<N → ∀ r i,
      ‖(W.diagonalVarianceProfile N r i:ℂ)-2/β.value‖≤C := by
  obtain ⟨C,hC,hb⟩ := W.diagonalVarianceProfile_uniform_bound
  refine ⟨C+2,by positivity,?_⟩
  intro N hN r i
  calc
    _ ≤ ‖(W.diagonalVarianceProfile N r i:ℂ)‖+‖(2:ℂ)/β.value‖ := norm_sub_le _ _
    _ ≤ C+2 := by
      apply add_le_add
      · simpa only [Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (W.diagonalVarianceProfile_nonneg N r i)] using hb N hN r i
      · cases β <;> norm_num [Beta.value]

/-- Equation (4.28), quantitatively and uniformly in the matrix size. -/
theorem scalarDiagonalCorrection_bound {d : ℕ} (P : Pencil k d)
    (Q : ℝ) (hQ : 0≤Q) (hK : ∀ r, (∑ a,∑ b,‖P.K r a b‖)≤Q) :
    ∃ C : ℝ, 0≤C ∧ ∀ N, 0<N → ∀
      (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) (M : ℝ), 0≤M →
      (∀ i a b, ‖G i i a b‖≤M) →
      ‖W.scalarDiagonalCorrection P G‖≤C*M^2/(N:ℝ) := by
  obtain ⟨C,hC,hc⟩ := W.diagonalVarianceCorrection_uniform_bound
  refine ⟨(k:ℝ)*C*Q^2,by positivity,?_⟩
  intro N hN G M hM hG
  exact normalized_diagonal_correction_bound P.K G
    (fun r i => (W.diagonalVarianceProfile N r i:ℂ)-2/β.value)
    C Q M hC hQ hM hK hG (hc N hN)

end WignerInput
end PolynomialWigner
