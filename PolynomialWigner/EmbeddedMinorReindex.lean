import PolynomialWigner.EmbeddedMinorResolvent

/-! A change of enumeration of surviving labels changes only the indices of
the actual minor inverse. This permits finite deletions to be performed in
any order while retaining a canonical ambient-label interpretation. -/
noncomputable section
namespace PolynomialWigner
variable {k d M N J : ℕ}

theorem Pencil.physicalResolvent_embedded_equiv (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (f : Fin M ≃ Fin N) :
    P.physicalResolvent z (embeddedInput X f.toEmbedding) =
      (P.physicalResolvent z X).submatrix f f := by
  unfold Pencil.physicalResolvent
  rw [P.evaluate_embeddedInput]
  change physicalBlocks (((P.evaluate z X).submatrix
    (Equiv.prodCongr (Equiv.refl (Fin (d+1))) f)
    (Equiv.prodCongr (Equiv.refl (Fin (d+1))) f))⁻¹) = _
  rw [Matrix.inv_submatrix_equiv]
  rfl

theorem Pencil.embeddedResolvent_trans_equiv (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) (f : Fin J ≃ Fin M) :
    P.embeddedResolvent z X (f.toEmbedding.trans e) =
      (P.embeddedResolvent z X e).submatrix f f := by
  exact P.physicalResolvent_embedded_equiv z (embeddedInput X e) f

/-- Two enumerations of exactly the same ambient labels are equivalent. -/
def embeddedIndexEquiv (e : Fin M ↪ Fin N) (f : Fin J ↪ Fin N)
    (h : Set.range e = Set.range f) : Fin M ≃ Fin J :=
  (Equiv.ofInjective e e.injective).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective f f.injective).symm)

@[simp] theorem embeddedIndexEquiv_apply (e : Fin M ↪ Fin N) (f : Fin J ↪ Fin N)
    (h : Set.range e = Set.range f) (i : Fin M) : f (embeddedIndexEquiv e f h i) = e i := by
  simp only [embeddedIndexEquiv, Equiv.trans_apply, Equiv.apply_ofInjective_symm]
  rfl

theorem embeddedIndexEquiv_trans (e : Fin M ↪ Fin N) (f : Fin J ↪ Fin N)
    (h : Set.range e = Set.range f) : (embeddedIndexEquiv e f h).toEmbedding.trans f = e := by
  apply Function.Embedding.ext
  intro i
  exact embeddedIndexEquiv_apply e f h i

theorem Pencil.embeddedResolvent_eq_of_range_eq (P : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (e : Fin M ↪ Fin N) (f : Fin J ↪ Fin N)
    (h : Set.range e = Set.range f) (i j : Fin M) :
    P.embeddedResolvent z X e i j =
      P.embeddedResolvent z X f (embeddedIndexEquiv e f h i) (embeddedIndexEquiv e f h j) := by
  have he := P.embeddedResolvent_trans_equiv z X f (embeddedIndexEquiv e f h)
  rw [embeddedIndexEquiv_trans] at he
  exact congrFun (congrFun he i) j

end PolynomialWigner
