import PolynomialWigner.ShiftedReciprocalIrreducibility
import PolynomialWigner.Regularity

/-! The irreducibility criterion for the very same canonical minimal pencil
used by the Fock, boundary and growth constructions. -/
noncomputable section
namespace PolynomialWigner

section Reindex
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem firstCoordinateProjection_submatrix_distinguished :
    (firstCoordinateProjection (κ := κ)).submatrix
      (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm =
      distinguished (Fintype.card κ) := by
  apply Matrix.ext
  intro i j
  have hi := distinguishedIndexEquiv_symm_eq_zero κ i
  have hj := distinguishedIndexEquiv_symm_eq_zero κ j
  simp only [Matrix.submatrix_apply,firstCoordinateProjection,distinguished,hi,hj]

theorem toMatrix_reindex_equiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : Basis (Unit ⊕ κ) ℂ V) (T : Module.End ℂ V) :
    LinearMap.toMatrix (B.reindex (distinguishedIndexEquiv κ))
      (B.reindex (distinguishedIndexEquiv κ)) T =
      (LinearMap.toMatrix B B T).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  apply Matrix.ext
  intro i j
  simp [LinearMap.toMatrix_apply,Basis.repr_reindex_apply]

end Reindex

section Pencil
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem polynomialMinimalPencil_normalized_coefficient (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (b₀ : PolynomialMinimalState p)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (z : ℂ)
    (hz : z ≠ constantTerm p)
    (ht : 1-(z+1-constantTerm p)*polynomialReciprocalOutput p b₀ ≠ 0) (r : Fin k) :
    let C := (descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B).reindex
      (distinguishedIndexEquiv κ)
    let F := scalarShiftEquiv b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht
    let L := polynomialMinimalPencil p hp b₀ hb hr hs B
    (L.constant z)⁻¹ * L.K r =
      LinearMap.toMatrix C C (F.toLinearMap.comp (polynomialReciprocalTuple p r)) := by
  intro C F L
  have he : L.constant z =
      (minimalIndexedConstant p b₀ hb hr B-z • firstCoordinateProjection).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    change (minimalIndexedConstant p b₀ hb hr B).submatrix _ _ - z • distinguished _ = _
    rw [← firstCoordinateProjection_submatrix_distinguished]
    rfl
  change (L.constant z)⁻¹ *
    (minimalIndexedCoefficient p b₀ hb hr B r).submatrix _ _ = _
  rw [he,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,
    minimalIndexed_normalized_coefficient p b₀ hb hr ho hs B z hz ht r]
  exact (toMatrix_reindex_equiv _ _).symm

/-- Proposition 2.9's reciprocal criterion for the constructed minimal pencil:
all assumptions concern the literal scalar polynomial level. -/
theorem polynomialMinimalPencil_normalizedIrreducible (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (E : ℝ)
    (hE : (E : ℂ) ≠ constantTerm p)
    (hi : Irreducible (p-algebraMap ℂ (NCPolynomial k) (E : ℂ))) :
    NormalizedIrreducible (polynomialMinimalPencil p hp b₀ hb hr hs B) E := by
  refine ⟨(polynomialMinimalPencil_constant_invertible_iff p hp b₀ hb hr ho hs B E).mpr hE,?_⟩
  have ht : 1-((E:ℂ)+1-constantTerm p)*polynomialReciprocalOutput p b₀ ≠ 0 := by
    rw [hb,mul_one]
    convert sub_ne_zero.mpr hE.symm using 1 <;> ring
  let F := scalarShiftEquiv b₀ (polynomialReciprocalOutput p) ((E:ℂ)+1-constantTerm p) ht
  let C := (descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B).reindex
    (distinguishedIndexEquiv κ)
  let A := fun r => F.toLinearMap.comp (polynomialReciprocalTuple p r)
  have hA : TupleIrreducible A := polynomialReciprocal_shift_irreducible p b₀ hN hb E hE ht hi
  have hmat : TupleIrreducible (fun r => Matrix.toLin' (LinearMap.toMatrix C C (A r))) := by
    apply tupleIrreducible_of_equiv_intertwine A _ C.equivFun _ hA
    intro r v
    simpa only [Matrix.toLin'_apply,Basis.equivFun_apply] using
      (LinearMap.toMatrix_mulVec_repr C C (A r) v).symm
  intro W hW
  apply hmat W
  intro r v hv
  have hh := hW r v hv
  rw [polynomialMinimalPencil_normalized_coefficient p hp b₀ hb hr ho hs B E hE ht r] at hh
  exact hh

/-- Only the scalar constant level needs to be added to the exceptional set
of reducible polynomial levels. -/
theorem polynomialMinimalPencil_normalizedIrreducible_outside_finite_levels
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (T : Set ℝ) (hT : T.Finite)
    (hi : ∀ E ∉ T, Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ))) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ E ∉ S,
      NormalizedIrreducible (polynomialMinimalPencil p hp b₀ hb hr hs B) E := by
  refine ⟨insert (constantTerm p).re T,hT.insert _,?_⟩
  intro E hE
  have hEt : E ∉ T := fun h => hE (Set.mem_insert_of_mem _ h)
  have hE0 : (E:ℂ) ≠ constantTerm p := by
    intro he
    have hre := congrArg Complex.re he
    apply hE
    exact Set.mem_insert_iff.mpr (Or.inl (by simpa using hre))
  exact polynomialMinimalPencil_normalizedIrreducible p hp b₀ hN hb hr ho hs B E hE0 (hi E hEt)

end Pencil
end PolynomialWigner
