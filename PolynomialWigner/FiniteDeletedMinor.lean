import PolynomialWigner.EmbeddedMinorConditioning
import Mathlib.Data.Fintype.EquivFin

/-! Canonical finite-deletion minors and their exact original-coordinate
independence. No new random matrix ensemble or normalization is introduced. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

local instance {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

variable {k d N : ℕ}

/-- Canonical enumeration of the surviving ambient labels. -/
def retainedIndex (S : Finset (Fin N)) : Fin (Sᶜ.card) ↪ Fin N :=
  Sᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem range_retainedIndex (S : Finset (Fin N)) :
    Set.range (retainedIndex S) = {i | i ∉ S} := by
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.mem_compl.mp (Sᶜ.equivFin.symm j).property
  · intro hi
    refine ⟨Sᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩, ?_⟩
    simp [retainedIndex]

theorem retained_dimension (S : Finset (Fin N)) : Sᶜ.card = N - S.card := by
  simp [Finset.card_compl]

/-- The original matrix tuple after deleting every label in `S`. -/
def deletedInput (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N)) :=
  embeddedInput X (retainedIndex S)

theorem deletedInput_hermitian (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (S : Finset (Fin N)) (hX : ∀ r, (X r).conjTranspose = X r) :
    ∀ r, (deletedInput X S r).conjTranspose = deletedInput X S r :=
  embeddedInput_hermitian X (retainedIndex S) hX

/-- All original coordinates incident to at least one deleted row. -/
def deletedIncidentEntries (S : Finset (Fin N)) : Finset (EntryIndex k N) :=
  Finset.univ.filter (fun a => a.2.1.1 ∈ S ∨ a.2.1.2 ∈ S)

@[simp] theorem mem_deletedIncidentEntries (S : Finset (Fin N)) (a : EntryIndex k N) :
    a ∈ deletedIncidentEntries S ↔ a.2.1.1 ∈ S ∨ a.2.1.2 ∈ S := by
  simp [deletedIncidentEntries]

theorem embeddedEntries_retainedIndex (S : Finset (Fin N)) :
    embeddedEntries (k := k) (retainedIndex S) = (deletedIncidentEntries S)ᶜ := by
  ext a
  simp

theorem deletedIncidentEntries_disjoint_retained (S : Finset (Fin N)) :
    Disjoint (deletedIncidentEntries (k := k) S) (embeddedEntries (retainedIndex S)) := by
  rw [embeddedEntries_retainedIndex]
  exact disjoint_compl_right

theorem range_erase_retainedIndex (S : Finset (Fin N)) {m : ℕ}
    (e : Fin (m+1) ↪ Fin N) (he : Set.range e = {i | i ∉ S}) (a : Fin (m+1)) :
    Set.range (eraseEmbeddedIndex e a) = {i | i ∉ insert (e a) S} := by
  rw [range_eraseEmbeddedIndex, he]
  ext i
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff,
    Finset.mem_insert, not_or]
  exact and_comm

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (W : WignerInput k β Ω μ)

/-- Simultaneous finite-row deletion removes every dependence on all incident
original entries, including entries shared by two deleted rows. -/
theorem independent_deleted_coordinates_input (S : Finset (Fin N)) :
    IndepFun (fun ω (a : deletedIncidentEntries (k := k) S) => W.entryTuple N ω a)
      (fun ω => deletedInput (fun r => W.X N r ω) S) μ :=
  W.independent_coordinates_embeddedInput (retainedIndex S) _
    (deletedIncidentEntries_disjoint_retained S)

theorem independent_deleted_coordinates_resolvent (P : Pencil k d) (z : ℂ)
    (S : Finset (Fin N)) :
    IndepFun (fun ω (a : deletedIncidentEntries (k := k) S) => W.entryTuple N ω a)
      (fun ω => P.physicalResolvent z (deletedInput (fun r => W.X N r ω) S)) μ :=
  W.independent_coordinates_embeddedResolvent P z (retainedIndex S) _
    (deletedIncidentEntries_disjoint_retained S)

end WignerInput
end PolynomialWigner
