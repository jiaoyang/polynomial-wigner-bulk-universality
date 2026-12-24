import PolynomialWigner.WignerCoordinateLaw
import PolynomialWigner.RandomSchurFluctuation
import PolynomialWigner.MinorResolventComparison

/-! Exact conditional Schur centering under the genuine Wigner coordinate product. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 1200000
local instance coordinateSchurMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
variable {k d N : ℕ}

theorem hermitianMatricesFromEntries_mix_row (i j : Fin (N+1)) (r : Fin k)
    (x y : EntryIndex k (N+1) → ℂ) :
    hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x) r i j=
      hermitianMatricesFromEntries y r i j := by
  by_cases hij : i ≤ j <;>
    simp [hermitianMatricesFromEntries, matricesFromEntries, hermitianEntryProjection,
      mixCoordinates, incidentEntries, hij]

theorem hermitianMatricesFromEntries_mix_column (i j : Fin (N+1)) (r : Fin k)
    (x y : EntryIndex k (N+1) → ℂ) :
    hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x) r j i=
      hermitianMatricesFromEntries y r j i := by
  by_cases hij : j ≤ i <;>
    simp [hermitianMatricesFromEntries, matricesFromEntries, hermitianEntryProjection,
      mixCoordinates, incidentEntries, hij]

theorem inputMinor_hermitianMatricesFromEntries_mix (i : Fin (N+1))
    (x y : EntryIndex k (N+1) → ℂ) :
    inputMinor (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) i=
      inputMinor (hermitianMatricesFromEntries x) i := by
  funext r j l
  by_cases hjl : i.succAbove j ≤ i.succAbove l <;>
    simp [inputMinor, physicalMinor, hermitianMatricesFromEntries, matricesFromEntries,
      hermitianEntryProjection, mixCoordinates, incidentEntries, hjl, Fin.succAbove_ne]

theorem Pencil.physicalRandomPart_mix_row (L : Pencil k d) (i j : Fin (N+1))
    (x y : EntryIndex k (N+1) → ℂ) :
    L.physicalRandomPart (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) i j=
      L.physicalRandomPart (hermitianMatricesFromEntries y) i j := by
  simp only [Pencil.physicalRandomPart, hermitianMatricesFromEntries_mix_row]

theorem Pencil.physicalRandomPart_mix_column (L : Pencil k d) (i j : Fin (N+1))
    (x y : EntryIndex k (N+1) → ℂ) :
    L.physicalRandomPart (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) j i=
      L.physicalRandomPart (hermitianMatricesFromEntries y) j i := by
  simp only [Pencil.physicalRandomPart, hermitianMatricesFromEntries_mix_column]

theorem Pencil.minorSelfEnergy_coordinateMix (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (x y : EntryIndex k (N+1) → ℂ) :
    L.minorSelfEnergy z (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) i=
      minorQuadraticForm (L.physicalRandomPart (hermitianMatricesFromEntries y))
        (L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i)) i := by
  simp only [Pencil.minorSelfEnergy, inputMinor_hermitianMatricesFromEntries_mix,
    minorQuadraticForm, L.physicalRandomPart_mix_row, L.physicalRandomPart_mix_column]

theorem Pencil.measurable_physicalRandomPart_entry (L : Pencil k d) (i j : Fin N)
    (α γ : Fin (d+1)) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => L.physicalRandomPart X i j α γ) := by
  simp only [Pencil.physicalRandomPart, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.measurable_sum
  intro r _
  have hr : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r) :=
    measurable_pi_apply r
  have hri : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r i) :=
    (measurable_pi_apply i).comp hr
  have hm : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r i j) :=
    (measurable_pi_apply j).comp hri
  exact hm.mul_const _

theorem Pencil.measurable_frozenMinorQuadraticForm_entry (L : Pencil k d)
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (i : Fin (N+1)) (α γ : Fin (d+1)) :
    Measurable (fun X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ =>
      minorQuadraticForm (L.physicalRandomPart X) Q i α γ) := by
  simp only [minorQuadraticForm, Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.measurable_sum
  intro j _
  apply Finset.measurable_sum
  intro l _
  apply Finset.measurable_sum
  intro a _
  apply Measurable.mul
  · apply Finset.measurable_sum
    intro b _
    exact (L.measurable_physicalRandomPart_entry i (i.succAbove j) α b).mul_const _
  · exact L.measurable_physicalRandomPart_entry (i.succAbove l) i a γ

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem frozenMinorSelfEnergy_integrable (L : Pencil k d) (i : Fin (N+1))
    (Q : Matrix (Fin N) (Fin N) (InternalMatrix d)) (α γ : Fin (d+1)) :
    Integrable (fun ω => W.frozenMinorSelfEnergy L i Q ω α γ) μ := by
  simp_rw [W.frozenMinorSelfEnergy_entry]
  apply integrable_finset_sum
  intro a _
  apply integrable_finset_sum
  intro b _
  apply Integrable.const_mul
  exact integrable_complex_product_of_second_moments (W.measurable_entry _ _ _ _)
    ((continuous_star.measurable : Measurable (star : ℂ → ℂ)).comp (W.measurable_entry _ _ _ _)) (W.moment_integrable _ _ _ _ 2)
    (by simpa only [norm_star] using W.moment_integrable (N+1) b.1 i (i.succAbove b.2) 2)

theorem physicalRandomPart_diagonal_integrable (L : Pencil k d) (i : Fin N) (α γ : Fin (d+1)) :
    Integrable (fun ω => L.physicalRandomPart (fun r => W.X N r ω) i i α γ) μ := by
  simp only [Pencil.physicalRandomPart, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact integrable_finset_sum _ (fun r _ => (W.entry_integrable N r i i).mul_const _)

theorem physicalRandomPart_diagonal_mean (L : Pencil k d) (i : Fin N) (α γ : Fin (d+1)) :
    (∫ ω, L.physicalRandomPart (fun r => W.X N r ω) i i α γ ∂μ)=0 := by
  simp only [Pencil.physicalRandomPart, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finset_sum _ (fun r _ => (W.entry_integrable N r i i).mul_const _)]
  simp only [integral_mul_const,W.centered,zero_mul,Finset.sum_const_zero]

theorem blockAverage_minorSelfEnergy (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (α γ : Fin (d+1)) (x : EntryIndex k (N+1) → ℂ) :
    blockAverage (W.entryMarginal (N+1)) (incidentEntries i)
      (fun y => L.minorSelfEnergy z (hermitianMatricesFromEntries y) i α γ) x=
      (((N+1:ℕ):ℂ)⁻¹)*L.variance
        (∑ j, L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i) j j) α γ := by
  let Q := L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i)
  change (∫ y, L.minorSelfEnergy z
    (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) i α γ
      ∂Measure.pi (W.entryMarginal (N+1)))=_
  simp_rw [L.minorSelfEnergy_coordinateMix]
  have hm : Measurable (fun y : EntryIndex k (N+1) → ℂ =>
      minorQuadraticForm (L.physicalRandomPart (hermitianMatricesFromEntries y))
        (L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i)) i α γ) :=
    (L.measurable_frozenMinorQuadraticForm_entry Q i α γ).comp
      (measurable_matricesFromEntries.comp measurable_hermitianEntryProjection)
  rw [W.integral_entryProduct _ _ hm]
  simp_rw [W.hermitianMatricesFromEntries_entryTuple]
  exact W.frozenMinorSelfEnergy_mean L i Q α γ

theorem blockAverage_actualSchurComplement (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (α γ : Fin (d+1)) (x : EntryIndex k (N+1) → ℂ) :
    blockAverage (W.entryMarginal (N+1)) (incidentEntries i)
      (fun y => L.actualSchurComplement z (hermitianMatricesFromEntries y) i α γ) x=
      L.constant z α γ-(((N+1:ℕ):ℂ)⁻¹)*L.variance
        (∑ j, L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i) j j) α γ := by
  let Q := L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i)
  change (∫ y, L.actualSchurComplement z
    (hermitianMatricesFromEntries (mixCoordinates (incidentEntries i) y x)) i α γ
      ∂Measure.pi (W.entryMarginal (N+1)))=_
  simp only [Pencil.actualSchurComplement,Matrix.sub_apply,L.physicalRandomPart_mix_row,
    L.minorSelfEnergy_coordinateMix]
  have hm : Measurable (fun y : EntryIndex k (N+1) → ℂ =>
      L.constant z α γ - L.physicalRandomPart (hermitianMatricesFromEntries y) i i α γ -
        minorQuadraticForm (L.physicalRandomPart (hermitianMatricesFromEntries y))
          (L.physicalResolvent z (inputMinor (hermitianMatricesFromEntries x) i)) i α γ) :=
    (measurable_const.sub
      ((L.measurable_physicalRandomPart_entry i i α γ).comp
        (measurable_matricesFromEntries.comp measurable_hermitianEntryProjection))).sub
      ((L.measurable_frozenMinorQuadraticForm_entry Q i α γ).comp
        (measurable_matricesFromEntries.comp measurable_hermitianEntryProjection))
  rw [W.integral_entryProduct _ _ hm]
  simp_rw [W.hermitianMatricesFromEntries_entryTuple]
  change (∫ ω, L.constant z α γ-L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ-
    W.frozenMinorSelfEnergy L i Q ω α γ ∂μ)=_
  have hs := integral_sub ((integrable_const (L.constant z α γ)).sub
    (W.physicalRandomPart_diagonal_integrable L i α γ))
    (W.frozenMinorSelfEnergy_integrable L i Q α γ)
  simp only [Pi.sub_apply] at hs
  rw [hs]
  have hc := integral_sub (integrable_const (L.constant z α γ))
    (W.physicalRandomPart_diagonal_integrable L i α γ)
  rw [hc,W.physicalRandomPart_diagonal_mean L i α γ]
  simp only [integral_const,measure_univ,ENNReal.toReal_one,one_smul,sub_zero]
  rw [W.frozenMinorSelfEnergy_mean L i Q α γ]
  simp [Q]

theorem blockCentered_actualSchurComplement (L : Pencil k d) (z : ℂ) (i : Fin (N+1))
    (α γ : Fin (d+1)) (ω : Ω) :
    blockCentered (W.entryMarginal (N+1)) (incidentEntries i)
      (fun y => L.actualSchurComplement z (hermitianMatricesFromEntries y) i α γ)
      (W.entryTuple (N+1) ω)=
      -L.physicalRandomPart (fun r => W.X (N+1) r ω) i i α γ-
        W.minorSelfEnergyFluctuation L z i ω α γ := by
  change L.actualSchurComplement z (hermitianMatricesFromEntries (W.entryTuple (N+1) ω)) i α γ-
    blockAverage (W.entryMarginal (N+1)) (incidentEntries i)
      (fun y => L.actualSchurComplement z (hermitianMatricesFromEntries y) i α γ)
      (W.entryTuple (N+1) ω)=_
  rw [W.blockAverage_actualSchurComplement]
  simp only [W.hermitianMatricesFromEntries_entryTuple,Pencil.actualSchurComplement,
    WignerInput.minorSelfEnergyFluctuation,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end WignerInput
end PolynomialWigner
