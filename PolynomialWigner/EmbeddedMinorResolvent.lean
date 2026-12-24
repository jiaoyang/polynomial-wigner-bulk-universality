import PolynomialWigner.MinorResolventComparison

/-! Principal minors retaining their original physical labels.  An embedding
records every previous deletion; deleting one more row is composition with
`Fin.succAboveEmb`, so the exact Schur identity applies at every depth. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {k d M N J : ℕ}

/-- Restrict every input matrix to the labels selected by an embedding. -/
def embeddedInput (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) : Fin k → Matrix (Fin M) (Fin M) ℂ :=
  fun r => (X r).submatrix e e

@[simp] theorem embeddedInput_apply (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) (r : Fin k) (i j : Fin M) :
    embeddedInput X e r i j = X r (e i) (e j) := rfl

@[simp] theorem embeddedInput_trans (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) (f : Fin J ↪ Fin M) :
    embeddedInput (embeddedInput X e) f = embeddedInput X (f.trans e) := rfl

theorem embeddedInput_hermitian (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) (hX : ∀ r, (X r).conjTranspose = X r) :
    ∀ r, (embeddedInput X e r).conjTranspose = embeddedInput X e r := by
  intro r
  simp only [embeddedInput, Matrix.conjTranspose_submatrix, hX]

/-- Retain the internal block index while embedding physical labels. -/
def embeddedPencilIndex (e : Fin M ↪ Fin N) :
    Fin (d+1) × Fin M ↪ Fin (d+1) × Fin N where
  toFun x := (x.1, e x.2)
  inj' := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Fin (d+1) × Fin N => z.1) h)
      (e.injective (congrArg (fun z : Fin (d+1) × Fin N => z.2) h))

theorem Pencil.evaluate_embeddedInput (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (e : Fin M ↪ Fin N) :
    P.evaluate z (embeddedInput X e) =
      (P.evaluate z X).submatrix (embeddedPencilIndex e) (embeddedPencilIndex e) := by
  ext ai bj
  simp [Pencil.evaluate, embeddedPencilIndex, e.injective.eq_iff]

/-- The new embedding after removing the indicated surviving physical row. -/
def eraseEmbeddedIndex (e : Fin (M+1) ↪ Fin N) (a : Fin (M+1)) : Fin M ↪ Fin N :=
  a.succAboveEmb.trans e

@[simp] theorem eraseEmbeddedIndex_apply (e : Fin (M+1) ↪ Fin N)
    (a : Fin (M+1)) (j : Fin M) : eraseEmbeddedIndex e a j = e (a.succAbove j) := rfl

@[simp] theorem inputMinor_embeddedInput
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin (M+1) ↪ Fin N) (a : Fin (M+1)) :
    inputMinor (embeddedInput X e) a = embeddedInput X (eraseEmbeddedIndex e a) := rfl

theorem range_eraseEmbeddedIndex (e : Fin (M+1) ↪ Fin N) (a : Fin (M+1)) :
    Set.range (eraseEmbeddedIndex e a) = Set.range e \ {e a} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨⟨a.succAbove j, rfl⟩, by
      simpa only [Set.mem_singleton_iff, eraseEmbeddedIndex_apply, e.injective.eq_iff]
        using Fin.succAbove_ne a j⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    have hja : j ≠ a := fun h => hj (by simp [h])
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hja
    exact ⟨i, congrArg e hi⟩

/-- The actual generalized resolvent of the selected principal input minor. -/
def Pencil.embeddedResolvent (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (e : Fin M ↪ Fin N) :=
  P.physicalResolvent z (embeddedInput X e)

/-- Exact rank-removal identity after any number of previous deletions. -/
theorem Pencil.embedded_resolvent_difference (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (e : Fin (M+1) ↪ Fin N) (a : Fin (M+1)) (i j : Fin M) :
    P.embeddedResolvent z X e (a.succAbove i) (a.succAbove j) -
      P.embeddedResolvent z X (eraseEmbeddedIndex e a) i j =
      P.embeddedResolvent z X e (a.succAbove i) a *
        P.actualSchurComplement z (embeddedInput X e) a *
        P.embeddedResolvent z X e a (a.succAbove j) := by
  exact P.actual_minor_resolvent_difference hP z hz (embeddedInput X e)
    (embeddedInput_hermitian X e hX) a i j

theorem Pencil.embedded_resolvent_expansion (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (e : Fin (M+1) ↪ Fin N) (a : Fin (M+1)) (i j : Fin M) :
    P.embeddedResolvent z X e (a.succAbove i) (a.succAbove j) =
      P.embeddedResolvent z X (eraseEmbeddedIndex e a) i j +
      P.embeddedResolvent z X e (a.succAbove i) a *
        P.actualSchurComplement z (embeddedInput X e) a *
        P.embeddedResolvent z X e a (a.succAbove j) := by
  have h := P.embedded_resolvent_difference hP z hz X hX e a i j
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem embeddedInput_eq_of_eq_on_range
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ) (e : Fin M ↪ Fin N)
    (h : ∀ r i j, i ∈ Set.range e → j ∈ Set.range e → X r i j = Y r i j) :
    embeddedInput X e = embeddedInput Y e := by
  funext r i j
  exact h r (e i) (e j) ⟨i, rfl⟩ ⟨j, rfl⟩

theorem Pencil.embeddedResolvent_eq_of_eq_on_range (P : Pencil k d) (z : ℂ)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ) (e : Fin M ↪ Fin N)
    (h : ∀ r i j, i ∈ Set.range e → j ∈ Set.range e → X r i j = Y r i j) :
    P.embeddedResolvent z X e = P.embeddedResolvent z Y e := by
  unfold Pencil.embeddedResolvent
  rw [embeddedInput_eq_of_eq_on_range X Y e h]

end PolynomialWigner
