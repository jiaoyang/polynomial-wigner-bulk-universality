import PolynomialWigner.WalkSupport
import PolynomialWigner.WignerLinearHighMoments
import PolynomialWigner.MatrixWalkExpansion

/-! Actual Wigner walk expectations, including repeated and conjugated entries.
The original independent upper-triangular coordinates supply singleton
cancellation and uniform moment bounds. -/
set_option maxHeartbeats 1200000
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

def walkEntryLabel {N n : ℕ} (r : Fin k) (w : Fin (n+1) → Fin N) (j : Fin n) : EntryIndex k N :=
  (r,⟨orderedEdge (w j.castSucc) (w j.succ),min_le_max⟩)

def walkEntryConjugation {N n : ℕ} (w : Fin (n+1) → Fin N) (j : Fin n) : Bool :=
  decide (w j.succ<w j.castSucc)

omit [IsProbabilityMeasure μ] in
theorem matrixWalkWeight_eq_mixedWord {N n : ℕ} (r : Fin k) (w : Fin (n+1) → Fin N) (ω : Ω) :
    matrixWalkWeight (W.X N r ω) w=
      mixedWord (walkEntryLabel r w) (walkEntryConjugation w)
        (fun a : EntryIndex k N => W.X N a.1 ω a.2.val.1 a.2.val.2) := by
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : w j.castSucc≤w j.succ
  · simp [walkEntryLabel,walkEntryConjugation,orderedEdge,conjugateChoice,h,not_lt.mpr h,
      min_eq_left h,max_eq_right h]
  · have hl : w j.succ<w j.castSucc := lt_of_not_ge h
    simp only [walkEntryLabel,walkEntryConjugation,orderedEdge,conjugateChoice,hl,decide_true,↓reduceIte,
      min_eq_right hl.le,max_eq_left hl.le]
    exact W.entry_eq_star_transpose _ _ _ _ _

theorem walkEntryLabel_multiplicity {N n : ℕ} (r : Fin k) (w : Fin (n+1) → Fin N) (j : Fin n) :
    wordMultiplicity (walkEntryLabel r w) (walkEntryLabel r w j)=
      wordMultiplicity (fun i : Fin n => orderedEdge (w i.castSucc) (w i.succ))
        (orderedEdge (w j.castSucc) (w j.succ)) := by
  simp only [wordMultiplicity,walkEntryLabel,Prod.mk.injEq,Subtype.mk.injEq,true_and]

theorem matrixWalkWeight_integrable {N n : ℕ} (r : Fin k) (w : Fin (n+1) → Fin N) :
    Integrable (fun ω => matrixWalkWeight (W.X N r ω) w) μ := by
  simp_rw [W.matrixWalkWeight_eq_mixedWord]
  exact integrable_mixedWord (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2) (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2)
    (W.independent_entries N) (fun a p _ => W.moment_integrable N a.1 a.2.val.1 a.2.val.2 p) _ _

theorem integral_matrixWalkWeight_zero_of_singleton {N n : ℕ} (r : Fin k)
    (w : Fin (n+1) → Fin N) {e : Fin N × Fin N} (he : e∈walkEdges w)
    (hc : wordMultiplicity (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ)) e=1) :
    (∫ω, matrixWalkWeight (W.X N r ω) w ∂μ)=0 := by
  classical
  have he' : ∃j : Fin n, orderedEdge (w j.castSucc) (w j.succ)=e := by
    simpa only [walkEdges,Finset.mem_image,Finset.mem_univ,true_and] using he
  obtain ⟨j,hj⟩ := he'
  have hcj : wordMultiplicity (fun i : Fin n => orderedEdge (w i.castSucc) (w i.succ))
      (orderedEdge (w j.castSucc) (w j.succ))=1 := by simpa only [hj] using hc
  simp_rw [W.matrixWalkWeight_eq_mixedWord]
  apply integral_mixedWord_zero_of_singleton (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    (fun a => W.centered N a.1 a.2.val.1 a.2.val.2) _ _ (walkEntryLabel r w j)
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [walkEntryLabel_multiplicity]
  exact hcj

theorem norm_integral_matrixWalkWeight_le {N n : ℕ} (hN : 0<N) (r : Fin k)
    (w : Fin (n+1) → Fin N) :
    ‖∫ω, matrixWalkWeight (W.X N r ω) w ∂μ‖≤
      (W.entryMomentBase n*(Real.sqrt N)⁻¹)^n := by
  simp_rw [W.matrixWalkWeight_eq_mixedWord]
  exact norm_integral_mixedWord_le (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    _ (mul_nonneg (zero_le_one.trans (W.entryMomentBase_ge_one n))
      (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (fun a p hp => W.entry_moment_le_base n p N hN hp a.1 a.2.val.1 a.2.val.2) _ _

end WignerInput
end PolynomialWigner
