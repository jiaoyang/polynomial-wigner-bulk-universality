import PolynomialWigner.ActualFluctuationWords
import PolynomialWigner.UniformSchurGrowth

/-! Embed every deleted minor back into the original matrix size by zeroing
incident input entries. Its retained inverse block is unchanged, and its
coordinate envelope can only decrease. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

theorem inverse_submatrix_of_zero_cross {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (hA : IsUnit A)
    (e : κ ↪ ι) (hz : ∀ i j, j ∉ Set.range e → A (e i) j = 0) :
    (A.submatrix e e)⁻¹ = (A⁻¹).submatrix e e := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have hs := Fintype.sum_of_injective e e.injective
    (fun l => A (e i) (e l) * A⁻¹ (e l) (e j))
    (fun l => A (e i) l * A⁻¹ l (e j))
    (fun l hl => by dsimp only; rw [hz i l hl, zero_mul]) (fun _ => rfl)
  have hm := congrFun (congrFun (Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)) (e i)) (e j)
  simpa only [Matrix.mul_apply, Matrix.submatrix_apply, hs, Matrix.one_apply,
    e.injective.eq_iff] using hm

variable {k d N : ℕ}

def maskDeletedEntries (S : Finset (Fin N)) (x : EntryIndex k N → ℂ) : EntryIndex k N → ℂ :=
  fun a => if a ∈ deletedIncidentEntries S then 0 else x a

theorem maskDeletedEntries_norm_le (S : Finset (Fin N)) (x : EntryIndex k N → ℂ)
    (a : EntryIndex k N) : ‖maskDeletedEntries S x a‖ ≤ ‖x a‖ := by
  simp only [maskDeletedEntries]
  split_ifs <;> simp

theorem entryNormEnvelope_maskDeletedEntries_le (S : Finset (Fin N))
    (x : EntryIndex k N → ℂ) : entryNormEnvelope (maskDeletedEntries S x) ≤ entryNormEnvelope x := by
  exact add_le_add_left (Finset.sum_le_sum (fun a _ => maskDeletedEntries_norm_le S x a)) 1

theorem hermitianMatricesFromEntries_mask (S : Finset (Fin N)) (x : EntryIndex k N → ℂ)
    (r : Fin k) (i j : Fin N) :
    hermitianMatricesFromEntries (maskDeletedEntries S x) r i j =
      if i ∈ S ∨ j ∈ S then 0 else hermitianMatricesFromEntries x r i j := by
  by_cases hij : i ≤ j
  · simp only [hermitianMatricesFromEntries, matricesFromEntries, dif_pos hij,
      hermitianEntryProjection, maskDeletedEntries, mem_deletedIncidentEntries]
    split_ifs <;> simp_all
  · simp only [hermitianMatricesFromEntries, matricesFromEntries, dif_neg hij,
      hermitianEntryProjection, maskDeletedEntries, mem_deletedIncidentEntries]
    split_ifs <;> simp_all [or_comm]

theorem deletedInput_mask (S : Finset (Fin N)) (x : EntryIndex k N → ℂ) :
    deletedInput (hermitianMatricesFromEntries (maskDeletedEntries S x)) S =
      deletedInput (hermitianMatricesFromEntries x) S := by
  apply embeddedInput_hermitianMatricesFromEntries_congr
  intro a ha
  rw [embeddedEntries_retainedIndex] at ha
  exact if_neg (Finset.mem_compl.mp ha)

theorem Pencil.paddedMinor_inverse (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (S : Finset (Fin N)) (x : EntryIndex k N → ℂ) :
    (P.evaluate z (deletedInput (hermitianMatricesFromEntries x) S))⁻¹ =
      ((P.evaluate z (hermitianMatricesFromEntries (maskDeletedEntries S x)))⁻¹).submatrix
        (embeddedPencilIndex (retainedIndex S)) (embeddedPencilIndex (retainedIndex S)) := by
  rw [← deletedInput_mask S x]
  rw [show deletedInput _ S = embeddedInput _ (retainedIndex S) from rfl,
    P.evaluate_embeddedInput]
  apply inverse_submatrix_of_zero_cross
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hP _ _ z (hermitianMatricesFromEntries_hermitian _) hz).1)
  · intro i j hj
    have hi : retainedIndex S i.2 ∉ S := by
      have h : retainedIndex S i.2 ∈ Set.range (retainedIndex S) := ⟨i.2, rfl⟩
      rwa [range_retainedIndex] at h
    have hjS : j.2 ∈ S := by
      by_contra hjS
      apply hj
      obtain ⟨a, ha⟩ := (show j.2 ∈ Set.range (retainedIndex S) by
        rw [range_retainedIndex]; exact hjS)
      exact ⟨(j.1, a), Prod.ext rfl ha⟩
    have hne : retainedIndex S i.2 ≠ j.2 := fun h => hi (h ▸ hjS)
    simp [Pencil.evaluate, embeddedPencilIndex, hne,
      hermitianMatricesFromEntries_mask, hjS]

theorem Pencil.deletedResolvent_eq_masked (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (S : Finset (Fin N)) (x : EntryIndex k N → ℂ) (i j : Fin N)
    (hi : i ∉ S) (hj : j ∉ S) :
    P.deletedResolvent z (hermitianMatricesFromEntries x) S i j =
      P.physicalResolvent z (hermitianMatricesFromEntries (maskDeletedEntries S x)) i j := by
  simp only [Pencil.deletedResolvent, dif_pos hi, dif_pos hj, Pencil.physicalResolvent]
  rw [P.paddedMinor_inverse hP z hz]
  ext a b
  simp [physicalBlocks_apply, embeddedPencilIndex, retainedIndex_retainedPosition]

end PolynomialWigner
