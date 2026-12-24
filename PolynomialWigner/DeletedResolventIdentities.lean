import PolynomialWigner.FiniteDeletedMinor
import PolynomialWigner.EmbeddedMinorReindex
import PolynomialWigner.EmbeddedSchurExpansion

/-! Resolvent minors indexed by their original ambient labels. The value is
zero when a requested endpoint is deleted. On valid endpoints it is the
actual inverse of the principal pencil minor. -/
noncomputable section
namespace PolynomialWigner
variable {k d N M : ℕ}

def retainedPosition (S : Finset (Fin N)) (i : Fin N) (hi : i ∉ S) : Fin Sᶜ.card :=
  Sᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩

@[simp] theorem retainedIndex_retainedPosition (S : Finset (Fin N))
    (i : Fin N) (hi : i ∉ S) : retainedIndex S (retainedPosition S i hi) = i := by
  simp [retainedPosition, retainedIndex]

def Pencil.deletedResolvent (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N))
    (i j : Fin N) : InternalMatrix d :=
  if hi : i ∉ S then if hj : j ∉ S then
    P.physicalResolvent z (deletedInput X S)
      (retainedPosition S i hi) (retainedPosition S j hj)
    else 0 else 0

def Pencil.deletedInverseDiagonal (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N))
    (i : Fin N) : InternalMatrix d := (P.deletedResolvent z X S i i)⁻¹

theorem Pencil.deletedResolvent_eq_embedded (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (S : Finset (Fin N))
    (e : Fin M ↪ Fin N) (he : Set.range e = {i | i ∉ S}) (i j : Fin M) :
    P.deletedResolvent z X S (e i) (e j) = P.embeddedResolvent z X e i j := by
  have hi : e i ∉ S := by
    have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
    rwa [he] at hmem
  have hj : e j ∉ S := by
    have hmem : e j ∈ Set.range e := ⟨j, rfl⟩
    rwa [he] at hmem
  have hr : Set.range (retainedIndex S) = Set.range e := by rw [range_retainedIndex, he]
  have hp (a : Fin M) (ha : e a ∉ S) :
      embeddedIndexEquiv (retainedIndex S) e hr (retainedPosition S (e a) ha) = a := by
    apply e.injective
    rw [embeddedIndexEquiv_apply, retainedIndex_retainedPosition]
  simp only [Pencil.deletedResolvent, dif_pos hi, dif_pos hj]
  change P.embeddedResolvent z X (retainedIndex S)
    (retainedPosition S (e i) hi) (retainedPosition S (e j) hj) = _
  simpa only [hp i hi, hp j hj] using
    P.embeddedResolvent_eq_of_range_eq z X (retainedIndex S) e hr
      (retainedPosition S (e i) hi) (retainedPosition S (e j) hj)

/-- Exact resolvent replacement in ambient labels for any enumeration of
the current surviving set. -/
theorem Pencil.deletedResolvent_expansion_embedded (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (S : Finset (Fin N))
    (e : Fin (M+1) ↪ Fin N) (he : Set.range e = {i | i ∉ S})
    (a : Fin (M+1)) (i j : Fin M) :
    P.deletedResolvent z X S (e (a.succAbove i)) (e (a.succAbove j)) =
      P.deletedResolvent z X (insert (e a) S) (e (a.succAbove i)) (e (a.succAbove j)) +
      P.deletedResolvent z X S (e (a.succAbove i)) (e a) *
        P.deletedInverseDiagonal z X S (e a) *
        P.deletedResolvent z X S (e a) (e (a.succAbove j)) := by
  have he' := range_erase_retainedIndex S e he a
  have hm := P.deletedResolvent_eq_embedded z X (insert (e a) S)
    (eraseEmbeddedIndex e a) he' i j
  simp only [eraseEmbeddedIndex_apply] at hm
  rw [hm]
  simp only [Pencil.deletedInverseDiagonal, P.deletedResolvent_eq_embedded z X S e he]
  have hs : P.actualSchurComplement z (embeddedInput X e) a =
      (P.embeddedResolvent z X e a a)⁻¹ :=
    P.actualSchurComplement_eq_diagonal_inv hP z hz (embeddedInput X e)
      (embeddedInput_hermitian X e hX) a
  rw [← hs]
  exact P.embedded_resolvent_expansion hP z hz X hX e a i j

theorem exists_survivingEmbedding (S : Finset (Fin N)) (a : Fin N) (ha : a ∉ S) :
    ∃ m : ℕ, ∃ e : Fin (m+1) ↪ Fin N, Set.range e = {i | i ∉ S} := by
  have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨a, Finset.mem_compl.mpr ha⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  let f : ↥Sᶜ ≃ Fin (m+1) := Sᶜ.equivFinOfCardEq hm
  let e : Fin (m+1) ↪ Fin N := f.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨m, e, ?_⟩
  ext i
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.mem_compl.mp (f.symm j).property
  · intro hi
    refine ⟨f ⟨i, Finset.mem_compl.mpr hi⟩, ?_⟩
    simp [e]

/-- The actual finite-deletion identity, with every index an original label. -/
theorem Pencil.deletedResolvent_expansion (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (S : Finset (Fin N))
    (a i j : Fin N) (ha : a ∉ S) (hi : i ∉ S) (hj : j ∉ S)
    (hia : i ≠ a) (hja : j ≠ a) :
    P.deletedResolvent z X S i j = P.deletedResolvent z X (insert a S) i j +
      P.deletedResolvent z X S i a * P.deletedInverseDiagonal z X S a *
        P.deletedResolvent z X S a j := by
  obtain ⟨m, e, he⟩ := exists_survivingEmbedding S a ha
  have hp (x : Fin N) (hx : x ∉ S) : ∃ b, e b = x := by
    change x ∈ Set.range e
    rw [he]
    exact hx
  obtain ⟨a', ha'⟩ := hp a ha
  obtain ⟨i', hi'⟩ := hp i hi
  obtain ⟨j', hj'⟩ := hp j hj
  have hia' : i' ≠ a' := by intro h; apply hia; rw [← hi', ← ha', h]
  have hja' : j' ≠ a' := by intro h; apply hja; rw [← hj', ← ha', h]
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hia'
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hja'
  simpa only [hi₀, hj₀, ha', hi', hj'] using
    P.deletedResolvent_expansion_embedded hP z hz X hX S e he a' i₀ j₀

theorem Pencil.deletedInverseDiagonal_mul_diagonal (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (S : Finset (Fin N))
    (i : Fin N) (hi : i ∉ S) :
    P.deletedInverseDiagonal z X S i * P.deletedResolvent z X S i i = 1 := by
  obtain ⟨m, e, he⟩ := exists_survivingEmbedding S i hi
  have hmem : i ∈ Set.range e := by rw [he]; exact hi
  obtain ⟨a, rfl⟩ := hmem
  unfold Pencil.deletedInverseDiagonal
  rw [P.deletedResolvent_eq_embedded z X S e he]
  change (P.physicalResolvent z (embeddedInput X e) a a)⁻¹ * _ = _
  rw [← P.actualSchurComplement_eq_diagonal_inv hP z hz _ (embeddedInput_hermitian X e hX)]
  exact P.actualSchurComplement_mul_diagonal hP z hz _ (embeddedInput_hermitian X e hX) a

theorem Pencil.diagonal_mul_deletedInverseDiagonal (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (S : Finset (Fin N))
    (i : Fin N) (hi : i ∉ S) :
    P.deletedResolvent z X S i i * P.deletedInverseDiagonal z X S i = 1 :=
  Matrix.mul_eq_one_comm.mp (P.deletedInverseDiagonal_mul_diagonal hP z hz X hX S i hi)

/-- Actual inverse-diagonal expansion used by the noncommutative word algebra. -/
theorem Pencil.deletedInverseDiagonal_expansion (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (S : Finset (Fin N))
    (a i : Fin N) (ha : a ∉ S) (hi : i ∉ S) (hia : i ≠ a) :
    P.deletedInverseDiagonal z X S i = P.deletedInverseDiagonal z X (insert a S) i -
      P.deletedInverseDiagonal z X S i * P.deletedResolvent z X S i a *
        P.deletedInverseDiagonal z X S a * P.deletedResolvent z X S a i *
        P.deletedInverseDiagonal z X (insert a S) i := by
  apply FluctuationWord.inverse_replacement
  · exact P.deletedInverseDiagonal_mul_diagonal hP z hz X hX S i hi
  · exact P.diagonal_mul_deletedInverseDiagonal hP z hz X hX (insert a S) i
      (by simp [hi, hia])
  · exact P.deletedResolvent_expansion hP z hz X hX S a i i ha hi hi hia hia

end PolynomialWigner
