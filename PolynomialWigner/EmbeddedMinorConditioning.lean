import PolynomialWigner.EmbeddedMinorResolvent
import PolynomialWigner.WignerRowConditioning
import PolynomialWigner.EntryConditioning
import PolynomialWigner.HermitianEntryJets

/-! Exact coordinate dependence of every finite principal minor. The retained
resolvent is measurable in precisely the original upper entries with both
endpoints retained. All coordinates incident to a deleted row are independent
of every measurable retained-minor observable. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

local instance {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))

variable {k d M N : ℕ}

/-- Original independent coordinates whose two endpoints survive. -/
def embeddedEntries (e : Fin M ↪ Fin N) : Finset (EntryIndex k N) :=
  Finset.univ.filter (fun a => a.2.1.1 ∈ Set.range e ∧ a.2.1.2 ∈ Set.range e)

@[simp] theorem mem_embeddedEntries (e : Fin M ↪ Fin N) (a : EntryIndex k N) :
    a ∈ embeddedEntries e ↔ a.2.1.1 ∈ Set.range e ∧ a.2.1.2 ∈ Set.range e := by
  simp [embeddedEntries]

/-- Fill unused upper entries by zero; their values do not affect the minor. -/
def extendEmbeddedEntries (e : Fin M ↪ Fin N)
    (y : ↥(embeddedEntries (k := k) e) → ℂ) : EntryIndex k N → ℂ :=
  fun a => if h : a ∈ embeddedEntries e then y ⟨a, h⟩ else 0

theorem measurable_extendEmbeddedEntries (e : Fin M ↪ Fin N) :
    Measurable (extendEmbeddedEntries (k := k) e) := by
  apply measurable_pi_lambda
  intro a
  unfold extendEmbeddedEntries
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_embeddedInput (e : Fin M ↪ Fin N) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => embeddedInput X e) := by
  apply measurable_pi_lambda
  intro r
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply (e j)).comp
    ((measurable_pi_apply (e i)).comp (measurable_pi_apply r))

theorem embeddedInput_matricesFromEntries_congr (e : Fin M ↪ Fin N)
    (z w : EntryIndex k N → ℂ) (h : ∀ a ∈ embeddedEntries e, z a = w a) :
    embeddedInput (matricesFromEntries z) e = embeddedInput (matricesFromEntries w) e := by
  funext r i j
  dsimp only [embeddedInput, Matrix.submatrix_apply, matricesFromEntries]
  split_ifs with hij
  · exact h (r, ⟨(e i, e j), hij⟩) (mem_embeddedEntries _ _ |>.mpr
      ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩)
  · exact congrArg star (h (r, ⟨(e j, e i), le_of_not_ge hij⟩)
      (mem_embeddedEntries _ _ |>.mpr ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩))

theorem embeddedInput_hermitianMatricesFromEntries_congr (e : Fin M ↪ Fin N)
    (z w : EntryIndex k N → ℂ) (h : ∀ a ∈ embeddedEntries e, z a = w a) :
    embeddedInput (hermitianMatricesFromEntries z) e =
      embeddedInput (hermitianMatricesFromEntries w) e := by
  apply embeddedInput_matricesFromEntries_congr
  intro a ha
  simp only [hermitianEntryProjection, h a ha]

/-- Reconstruct the minor using only the surviving independent coordinates. -/
def embeddedInputFromEntries (e : Fin M ↪ Fin N)
    (y : ↥(embeddedEntries (k := k) e) → ℂ) :
    Fin k → Matrix (Fin M) (Fin M) ℂ :=
  embeddedInput (matricesFromEntries (extendEmbeddedEntries e y)) e

theorem measurable_embeddedInputFromEntries (e : Fin M ↪ Fin N) :
    Measurable (embeddedInputFromEntries (k := k) e) :=
  (measurable_embeddedInput e).comp
    (measurable_matricesFromEntries.comp (measurable_extendEmbeddedEntries e))

theorem embeddedInputFromEntries_restrict (e : Fin M ↪ Fin N) (z : EntryIndex k N → ℂ) :
    embeddedInputFromEntries e (fun a => z a) = embeddedInput (matricesFromEntries z) e := by
  apply embeddedInput_matricesFromEntries_congr
  intro a ha
  simp [extendEmbeddedEntries, ha]

theorem Pencil.measurable_embeddedResolvent (P : Pencil k d) (z : ℂ)
    (e : Fin M ↪ Fin N) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => P.embeddedResolvent z X e) :=
  (P.measurable_physicalResolvent z).comp (measurable_embeddedInput e)

/-- Freezing all retained coordinates freezes the entire genuine resolvent. -/
theorem Pencil.embeddedResolvent_entries_congr (P : Pencil k d) (z : ℂ)
    (e : Fin M ↪ Fin N) (x y : EntryIndex k N → ℂ)
    (h : ∀ a ∈ embeddedEntries e, x a = y a) :
    P.embeddedResolvent z (hermitianMatricesFromEntries x) e =
      P.embeddedResolvent z (hermitianMatricesFromEntries y) e := by
  unfold Pencil.embeddedResolvent
  rw [embeddedInput_hermitianMatricesFromEntries_congr e x y h]

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (W : WignerInput k β Ω μ)

theorem embeddedInputFromEntries_actual (e : Fin M ↪ Fin N) (ω : Ω) :
    embeddedInputFromEntries e (fun a => W.entryTuple N ω a) =
      embeddedInput (fun r => W.X N r ω) e := by
  rw [embeddedInputFromEntries_restrict, W.matricesFromEntries_entryTuple]

theorem measurable_actual_embeddedInput (e : Fin M ↪ Fin N) :
    Measurable (fun ω => embeddedInput (fun r => W.X N r ω) e) := by
  have h := (measurable_embeddedInput e).comp
    (measurable_matricesFromEntries.comp (W.measurable_entryTuple N))
  simpa only [Function.comp_def, W.matricesFromEntries_entryTuple] using h

/-- Any disjoint original-coordinate family is independent of the retained input. -/
theorem independent_coordinates_embeddedInput (e : Fin M ↪ Fin N)
    (S : Finset (EntryIndex k N)) (hS : Disjoint S (embeddedEntries e)) :
    IndepFun (fun ω (a : S) => W.entryTuple N ω a)
      (fun ω => embeddedInput (fun r => W.X N r ω) e) μ := by
  have hi : iIndepFun (fun (a : EntryIndex k N) ω => W.entryTuple N ω a) μ :=
    W.independent_entries N
  have hm : ∀ a : EntryIndex k N, Measurable (fun ω => W.entryTuple N ω a) :=
    fun a => W.measurable_entry N a.1 a.2.1.1 a.2.1.2
  have h : IndepFun (fun ω (a : S) => W.entryTuple N ω a)
      (fun ω (a : embeddedEntries (k := k) e) => W.entryTuple N ω a) μ :=
    hi.indepFun_finset S (embeddedEntries e) hS hm
  have hc := h.comp measurable_id (measurable_embeddedInputFromEntries e)
  simpa only [Function.comp_def, id_eq, W.embeddedInputFromEntries_actual] using hc

theorem independent_coordinates_embedded_observable {T : Type*} [MeasurableSpace T]
    (e : Fin M ↪ Fin N) (S : Finset (EntryIndex k N))
    (hS : Disjoint S (embeddedEntries e))
    (F : (Fin k → Matrix (Fin M) (Fin M) ℂ) → T) (hF : Measurable F) :
    IndepFun (fun ω (a : S) => W.entryTuple N ω a)
      (fun ω => F (embeddedInput (fun r => W.X N r ω) e)) μ :=
  (W.independent_coordinates_embeddedInput e S hS).comp measurable_id hF

theorem independent_coordinates_embeddedResolvent (P : Pencil k d) (z : ℂ)
    (e : Fin M ↪ Fin N) (S : Finset (EntryIndex k N))
    (hS : Disjoint S (embeddedEntries e)) :
    IndepFun (fun ω (a : S) => W.entryTuple N ω a)
      (fun ω => P.embeddedResolvent z (fun r => W.X N r ω) e) μ :=
  W.independent_coordinates_embedded_observable e S hS _ (P.measurable_physicalResolvent z)

end WignerInput
end PolynomialWigner
