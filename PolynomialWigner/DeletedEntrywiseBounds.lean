import PolynomialWigner.FiniteMinorEntrywiseBounds
import PolynomialWigner.DeletedResolventIdentities
import PolynomialWigner.EntrywiseDysonBranch

/-! Actual finite-deletion resolvents inherit entrywise closeness from the
original resolvent, with a fixed factor for each deleted physical row. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

@[simp] theorem Pencil.deletedResolvent_empty (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    P.deletedResolvent z X ∅ i j=P.physicalResolvent z X i j := by
  have hr : Set.range (Function.Embedding.refl (Fin N))={i | i∉(∅:Finset (Fin N))} := by ext i; simp
  simpa only [Pencil.embeddedResolvent,embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id] using
    P.deletedResolvent_eq_embedded z X ∅ (Function.Embedding.refl (Fin N)) hr i j

 theorem Pencil.deletedResolvent_entrywise_bound (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : P.entrywiseDysonError D z X ≤ δ)
    (S : Finset (Fin N))
    (hsmall : (d+1:ℝ)^2*((2:ℝ)^S.card*δ)*‖(D.M z)⁻¹‖ ≤ 1/2)
    (i j : Fin N) (hi : i∉S) (hj : j∉S) :
    ‖P.deletedResolvent z X S i j-(if i=j then D.M z else 0)‖ ≤ (2:ℝ)^S.card*δ := by
  apply finite_deletion_entrywise_bound (P.deletedResolvent z X)
    (fun S i _=>P.deletedInverseDiagonal z X S i) (D.M z) (D.M z)⁻¹
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))) δ hδ
    (fun i j=>by simpa using (P.entry_error_le D z X i j).trans hclose)
    (fun S a ha=>P.deletedInverseDiagonal_mul_diagonal hP z hz X hX S a ha)
    ?_ S hsmall i j hi hj
  intro S a i j ha hi hj
  have hi' : i∉S := fun h=>hi (Finset.mem_insert_of_mem h)
  have hj' : j∉S := fun h=>hj (Finset.mem_insert_of_mem h)
  have hia : i≠a := by intro h; subst i; exact hi (Finset.mem_insert_self _ _)
  have hja : j≠a := by intro h; subst j; exact hj (Finset.mem_insert_self _ _)
  have hh := P.deletedResolvent_expansion hP z hz X hX S a i j ha hi' hj' hia hja
  rw [hh]
  abel

 theorem Pencil.deletedInverseDiagonal_bound (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (z : ℂ) (hz : z.im≠0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : P.entrywiseDysonError D z X ≤ δ)
    (S : Finset (Fin N))
    (hsmall : (d+1:ℝ)^2*((2:ℝ)^S.card*δ)*‖(D.M z)⁻¹‖ ≤ 1/2)
    (i : Fin N) (hi : i∉S) :
    ‖P.deletedInverseDiagonal z X S i‖ ≤ 2*‖(D.M z)⁻¹‖ := by
  apply internalMatrix_leftInverse_norm_of_close _ _ (D.M z) (D.M z)⁻¹
    (P.deletedInverseDiagonal_mul_diagonal hP z hz X hX S i hi)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz)))
  apply le_trans _ hsmall
  gcongr
  simpa using P.deletedResolvent_entrywise_bound hP D z hz X hX δ hδ hclose S hsmall i i hi hi

end PolynomialWigner
