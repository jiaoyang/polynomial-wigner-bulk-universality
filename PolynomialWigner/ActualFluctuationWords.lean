import PolynomialWigner.DeletedResolventIdentities
import PolynomialWigner.CoordinateBlockAverages

/-! The finite word algebra evaluated at genuine deleted-minor resolvents,
with measurable everywhere-Hermitian coordinate functions and exact
deleted-row avoidance. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner
local instance {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {k d N : ℕ}

theorem Pencil.measurable_deletedResolvent (P : Pencil k d) (z : ℂ)
    (S : Finset (Fin N)) (i j : Fin N) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ => P.deletedResolvent z X S i j) := by
  by_cases hi : i ∉ S
  · by_cases hj : j ∉ S
    · simp only [Pencil.deletedResolvent, dif_pos hi, dif_pos hj]
      exact ((measurable_pi_apply (retainedPosition S j hj)).comp
      (measurable_pi_apply (retainedPosition S i hi))).comp
        ((P.measurable_physicalResolvent z).comp (measurable_embeddedInput (retainedIndex S)))
    · simpa only [Pencil.deletedResolvent, dif_pos hi, dif_neg hj] using
        (measurable_const : Measurable (fun _ : Fin k → Matrix (Fin N) (Fin N) ℂ =>
          (0 : InternalMatrix d)))
  · simpa only [Pencil.deletedResolvent, dif_neg hi] using
      (measurable_const : Measurable (fun _ : Fin k → Matrix (Fin N) (Fin N) ℂ =>
        (0 : InternalMatrix d)))

theorem Pencil.measurable_deletedInverseDiagonal (P : Pencil k d) (z : ℂ)
    (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun X : Fin k → Matrix (Fin N) (Fin N) ℂ =>
      P.deletedInverseDiagonal z X S i) :=
  measurable_matrix_nonsing_inv.comp (P.measurable_deletedResolvent z S i i)

theorem Pencil.deletedResolvent_entries_congr (P : Pencil k d) (z : ℂ)
    (S : Finset (Fin N)) (i j : Fin N) (x y : EntryIndex k N → ℂ)
    (h : ∀ a ∈ embeddedEntries (retainedIndex S), x a = y a) :
    P.deletedResolvent z (hermitianMatricesFromEntries x) S i j =
      P.deletedResolvent z (hermitianMatricesFromEntries y) S i j := by
  have hi := embeddedInput_hermitianMatricesFromEntries_congr (retainedIndex S) x y h
  unfold Pencil.deletedResolvent deletedInput
  split_ifs <;> first | rw [hi] | rfl

theorem Pencil.deletedResolvent_avoids_deleted (P : Pencil k d) (z : ℂ)
    (S : Finset (Fin N)) (i j : Fin N) :
    AvoidsCoordinates (deletedIncidentEntries S)
      (fun x : EntryIndex k N → ℂ => P.deletedResolvent z (hermitianMatricesFromEntries x) S i j) := by
  intro x y hxy
  apply P.deletedResolvent_entries_congr
  intro a ha
  apply hxy a
  rw [embeddedEntries_retainedIndex] at ha
  exact Finset.mem_compl.mp ha

namespace FluctuationWord

/-- Actual block evaluation of each formal inverse/off-diagonal atom. -/
def actualAtom (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Atom (Fin N) → InternalMatrix d
  | .inverse S i => P.deletedInverseDiagonal z X S i
  | .off S i j => P.deletedResolvent z X S i j

/-- Everywhere-Hermitian extension to the independent upper-entry coordinates. -/
def coordinateAtom (P : Pencil k d) (z : ℂ) (b : Atom (Fin N))
    (x : EntryIndex k N → ℂ) : InternalMatrix d :=
  actualAtom P z (hermitianMatricesFromEntries x) b

theorem measurable_actualAtom (P : Pencil k d) (z : ℂ) (b : Atom (Fin N)) :
    Measurable (fun X => actualAtom P z X b) := by
  cases b with
  | inverse S i => exact P.measurable_deletedInverseDiagonal z S i
  | off S i j => exact P.measurable_deletedResolvent z S i j

theorem measurable_coordinateAtom (P : Pencil k d) (z : ℂ) (b : Atom (Fin N)) :
    Measurable (coordinateAtom P z b) :=
  (measurable_actualAtom P z b).comp
    (measurable_matricesFromEntries.comp measurable_hermitianEntryProjection)

/-- The abstract word replacement is an identity for actual resolvents. -/
theorem actualAtom_delete_expansion (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (a : Fin N) (b : Atom (Fin N)) (hb : b.Valid) (ha : b.Fresh a) :
    actualAtom P z X b = actualAtom P z X (b.delete a) +
      (b.sign : InternalMatrix d) * eval (actualAtom P z X) (b.correction a) := by
  cases b with
  | inverse S i =>
    have h := P.deletedInverseDiagonal_expansion hP z hz X hX S a i ha.1 hb (Ne.symm ha.2)
    simpa only [actualAtom, Atom.delete, Atom.sign, Atom.correction, eval_cons, eval_nil,
      mul_one, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg, mul_assoc] using h
  | off S i j =>
    have h := P.deletedResolvent_expansion hP z hz X hX S a i j ha.1 hb.1 hb.2.1
      (Ne.symm ha.2.1) (Ne.symm ha.2.2)
    simpa only [actualAtom, Atom.delete, Atom.sign, Atom.correction, eval_cons, eval_nil,
      mul_one, Int.cast_one, one_mul, mul_assoc] using h

theorem coordinateAtom_delete_expansion (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (a : Fin N) (b : Atom (Fin N)) (hb : b.Valid) (ha : b.Fresh a)
    (x : EntryIndex k N → ℂ) :
    coordinateAtom P z b x = coordinateAtom P z (b.delete a) x +
      (b.sign : InternalMatrix d) * eval (fun c => coordinateAtom P z c x) (b.correction a) :=
  actualAtom_delete_expansion P hP z hz _ (hermitianMatricesFromEntries_hermitian x) a b hb ha

def Atom.deletedLabels : Atom (Fin N) → Finset (Fin N)
  | .inverse S _ => S
  | .off S _ _ => S

theorem coordinateAtom_avoids_deleted (P : Pencil k d) (z : ℂ) (b : Atom (Fin N)) :
    AvoidsCoordinates (deletedIncidentEntries b.deletedLabels) (coordinateAtom P z b) := by
  cases b with
  | inverse S i =>
    intro x y hxy
    exact congrArg (fun A : InternalMatrix d => A⁻¹)
      (P.deletedResolvent_avoids_deleted z S i i x y hxy)
  | off S i j => exact P.deletedResolvent_avoids_deleted z S i j

/-- A factor with row `a` deleted is unchanged by all coordinates incident
to `a`, including the shared coordinates in any other deleted row. -/
theorem coordinateAtom_avoids_incident (P : Pencil k d) (z : ℂ)
    (a : Fin (N+1)) (b : Atom (Fin (N+1))) (ha : a ∈ b.deletedLabels) :
    AvoidsCoordinates (incidentEntries a) (coordinateAtom P z b) := by
  intro x y hxy
  apply coordinateAtom_avoids_deleted P z b x y
  intro c hc
  apply hxy c
  intro hci
  apply hc
  simp only [incidentEntries, Finset.mem_filter, Finset.mem_univ, true_and] at hci
  rw [mem_deletedIncidentEntries]
  rcases hci with h|h
  · exact Or.inl (h ▸ ha)
  · exact Or.inr (h ▸ ha)

end FluctuationWord
end PolynomialWigner
