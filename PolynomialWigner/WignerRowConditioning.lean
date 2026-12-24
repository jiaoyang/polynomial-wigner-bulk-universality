import PolynomialWigner.WignerRowMoments
import PolynomialWigner.SchurMinor
import Mathlib.Topology.Instances.Matrix

/-! Actual leave-one-out independence. The entire off-diagonal Wigner row
is independent of the full input minor and every measurable function of it,
including the genuine minor generalized resolvent. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
local instance rowConditioningMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance rowConditioningMatrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {k N : ℕ}

def incidentEntries (i : Fin (N+1)) : Finset (EntryIndex k (N+1)) :=
  Finset.univ.filter (fun a => a.2.1.1 = i ∨ a.2.1.2 = i)

def minorEntries (i : Fin (N+1)) : Finset (EntryIndex k (N+1)) :=
  (incidentEntries (k := k) i)ᶜ

theorem rowEntryIndex_mem_incident (i : Fin (N+1)) (a : Fin k × Fin N) :
    rowEntryIndex i a ∈ incidentEntries i := by
  by_cases h : i ≤ i.succAbove a.2
  · simp [incidentEntries, rowEntryIndex, min_eq_left h]
  · simp [incidentEntries, rowEntryIndex, max_eq_left (le_of_not_ge h)]

def minorEntryIndex (i : Fin (N+1)) (r : Fin k) (j l : Fin N) : EntryIndex k (N+1) :=
  (r, ⟨(min (i.succAbove j) (i.succAbove l), max (i.succAbove j) (i.succAbove l)), min_le_max⟩)

theorem minorEntryIndex_mem (i : Fin (N+1)) (r : Fin k) (j l : Fin N) :
    minorEntryIndex i r j l ∈ minorEntries i := by
  by_cases h : i.succAbove j ≤ i.succAbove l
  · simp [minorEntries, incidentEntries, minorEntryIndex, min_eq_left h, max_eq_right h,
      Fin.succAbove_ne]
  · simp [minorEntries, incidentEntries, minorEntryIndex, min_eq_right (le_of_not_ge h),
      max_eq_left (le_of_not_ge h), Fin.succAbove_ne]

def rowFromEntries (i : Fin (N+1)) (y : ↥(incidentEntries (k := k) i) → ℂ)
    (a : Fin k × Fin N) : ℂ :=
  if i ≤ i.succAbove a.2 then y ⟨rowEntryIndex i a,rowEntryIndex_mem_incident i a⟩
  else star (y ⟨rowEntryIndex i a,rowEntryIndex_mem_incident i a⟩)

def minorFromEntries (i : Fin (N+1)) (y : ↥(minorEntries (k := k) i) → ℂ)
    (r : Fin k) (j l : Fin N) : ℂ :=
  if i.succAbove j ≤ i.succAbove l then y ⟨minorEntryIndex i r j l,minorEntryIndex_mem i r j l⟩
  else star (y ⟨minorEntryIndex i r j l,minorEntryIndex_mem i r j l⟩)

theorem measurable_rowFromEntries (i : Fin (N+1)) : Measurable (rowFromEntries (k := k) i) := by
  apply measurable_pi_lambda
  intro a
  unfold rowFromEntries
  split_ifs
  · exact measurable_pi_apply _
  · exact continuous_star.measurable.comp (measurable_pi_apply _)

theorem measurable_minorFromEntries (i : Fin (N+1)) : Measurable (minorFromEntries (k := k) i) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro l
  unfold minorFromEntries
  split_ifs
  · exact measurable_pi_apply _
  · exact continuous_star.measurable.comp (measurable_pi_apply _)

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (W : WignerInput k β Ω μ)

theorem rowFromEntries_actual (i : Fin (N+1)) (ω : Ω) :
    rowFromEntries i (fun a => W.X (N+1) a.1.1 ω a.1.2.1.1 a.1.2.1.2) =
      fun a => W.offDiagonalRow i a ω := by
  funext a
  unfold rowFromEntries
  split_ifs with h
  · simp [rowEntryIndex, offDiagonalRow, min_eq_left h, max_eq_right h]
  · simp only [rowEntryIndex, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
      offDiagonalRow]
    exact (W.entry_eq_star_transpose _ _ _ _ _).symm

theorem minorFromEntries_actual (i : Fin (N+1)) (ω : Ω) :
    minorFromEntries i (fun a => W.X (N+1) a.1.1 ω a.1.2.1.1 a.1.2.1.2) =
      inputMinor (fun r => W.X (N+1) r ω) i := by
  funext r j l
  unfold minorFromEntries
  split_ifs with h
  · simp [minorEntryIndex, inputMinor, physicalMinor, min_eq_left h, max_eq_right h]
  · simp only [minorEntryIndex, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h),
      inputMinor, physicalMinor, Matrix.submatrix_apply]
    exact (W.entry_eq_star_transpose _ _ _ _ _).symm

/-- The original row is independent of the entire original minor tuple. -/
theorem independent_row_inputMinor (i : Fin (N+1)) :
    IndepFun (fun ω a => W.offDiagonalRow i a ω)
      (fun ω => inputMinor (fun r => W.X (N+1) r ω) i) μ := by
  have hd : Disjoint (incidentEntries (k := k) i) (minorEntries (k := k) i) := by
    exact disjoint_compl_right
  have h := (W.independent_entries (N+1)).indepFun_finset
    (incidentEntries i) (minorEntries i) hd
    (fun a => W.measurable_entry _ _ _ _)
  have hc := h.comp (measurable_rowFromEntries i) (measurable_minorFromEntries i)
  simpa only [Function.comp_def, W.rowFromEntries_actual, W.minorFromEntries_actual] using hc

/-- Independence is preserved by every measurable minor observable. -/
theorem independent_row_minor_observable {T : Type*} [MeasurableSpace T]
    (i : Fin (N+1)) (F : (Fin k → Matrix (Fin N) (Fin N) ℂ) → T) (hF : Measurable F) :
    IndepFun (fun ω a => W.offDiagonalRow i a ω)
      (fun ω => F (inputMinor (fun r => W.X (N+1) r ω) i)) μ := by
  exact (W.independent_row_inputMinor i).comp measurable_id hF

end WignerInput

/-- Matrix inversion is globally measurable, including its prescribed value
at singular matrices, by the determinant--adjugate formula. -/
theorem measurable_matrix_nonsing_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℂ => A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

theorem Pencil.measurable_evaluate {d : ℕ} (L : Pencil k d) (z : ℂ) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => L.evaluate z X) := by
  apply measurable_pi_lambda
  intro ai
  apply measurable_pi_lambda
  intro bj
  unfold Pencil.evaluate
  apply measurable_const.sub
  apply Finset.measurable_sum
  intro r _
  have hentry : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r ai.2 bj.2) := by
    have hr : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r) := measurable_pi_apply r
    have hri : Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => X r ai.2) :=
      (measurable_pi_apply ai.2).comp hr
    exact (measurable_pi_apply bj.2).comp hri
  exact hentry.const_mul _

theorem Pencil.measurable_physicalResolvent {d : ℕ} (L : Pencil k d) (z : ℂ) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => L.physicalResolvent z X) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro a
  apply measurable_pi_lambda
  intro b
  exact (((measurable_pi_apply (b,j)).comp (measurable_pi_apply (a,i))).comp
    measurable_matrix_nonsing_inv).comp (L.measurable_evaluate z)

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (W : WignerInput k β Ω μ)

/-- Independence of the row and the actual inverse minor, without an
auxiliary probabilistic assumption on resolvents. -/
theorem independent_row_minor_resolvent {d : ℕ} (L : Pencil k d) (z : ℂ) (i : Fin (N+1)) :
    IndepFun (fun ω a => W.offDiagonalRow i a ω)
      (fun ω => L.physicalResolvent z (inputMinor (fun r => W.X (N+1) r ω) i)) μ :=
  W.independent_row_minor_observable i _ (L.measurable_physicalResolvent z)

end WignerInput
end PolynomialWigner
