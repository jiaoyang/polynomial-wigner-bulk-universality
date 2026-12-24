import PolynomialWigner_Paper.LoopBridge
import PolynomialWigner_Paper.PolynomialCertificate
import PolynomialWigner.MinimalPencilIrreducibility
import PolynomialWigner.RealMinimalPencil

/-! Proposition 2.9. Transport the *two* minimality conditions, with the
input and output in the same coordinates as the literal Schur certificate. -/
noncomputable section
namespace PolynomialWigner.Paper45
open Module
set_option maxHeartbeats 1400000
variable {k : ℕ}

theorem descriptorTransport {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (A : Fin k → Module.End ℂ V)
    (B : Fin k → Module.End ℂ U) (b : V) (u : U) (c : V →ₗ[ℂ] ℂ) (d : U →ₗ[ℂ] ℂ)
    (e : V ≃ₗ[ℂ] U) (ha : ∀ r v, e (A r v) = B r (e v))
    (hb : e b = u) (hc : d.comp e.toLinearMap = c)
    (hr : DescriptorReachable A b) (ho : Observable A c) :
    DescriptorReachable B u ∧ Observable B d := by
  have inv (W : Submodule ℂ U) (hw : TupleInvariant B W) :
      TupleInvariant A (W.comap e.toLinearMap) := by
    intro r v hv
    change e (A r v) ∈ W
    rw [ha]
    exact hw r _ hv
  constructor
  · intro W hw hu
    have he := hr _ (inv W hw) (show e b ∈ W by rwa [hb])
    apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := e.surjective v
    exact (show x ∈ W.comap e.toLinearMap by rw [he]; exact Submodule.mem_top)
  · intro W hw hd
    have he := ho _ (inv W hw) (by rw [← hc]; exact fun _ hx => hd hx)
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨x,rfl⟩ := e.surjective v
    have hx : x ∈ W.comap e.toLinearMap := hv
    rw [he, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _

theorem canonicalMinimal {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (z : ℂ) (hz : z ≠ constantTerm p) :
    let L := polynomialMinimalPencil p hp b hb hr hs B
    let A := fun r => Matrix.toLin' ((L.constant z)⁻¹ * L.K r)
    DescriptorReachable A (fun i => (L.constant z)⁻¹ i 0) ∧ Observable A (LinearMap.proj 0) := by
  intro L A
  let C := (descriptorSchurBasis b (polynomialReciprocalOutput p) hb B).reindex
    (distinguishedIndexEquiv κ)
  have hc : C 0 = b := by simp [C, Basis.reindex_apply]
  have out : (LinearMap.proj 0).comp C.equivFun.toLinearMap = polynomialReciprocalOutput p := by
    apply C.ext
    intro i
    change C.equivFun (C i) 0 = _
    rw [Basis.equivFun_self]
    by_cases hi : i = 0
    · rw [if_pos hi, hi, hc, hb]
    rw [if_neg hi]
    have hi' : (distinguishedIndexEquiv κ).symm i ≠ Sum.inl () :=
      mt (distinguishedIndexEquiv_symm_eq_zero κ i).mp hi
    simp only [C, Basis.reindex_apply]
    cases h : (distinguishedIndexEquiv κ).symm i with
    | inl u => exact (hi' (by cases u; exact h)).elim
    | inr j =>
      rw [descriptorSchurBasis_inr]
      exact (B j).property.symm
  obtain ⟨ht, hreach, hobs⟩ := polynomialReciprocal_shift_minimal p b hb hr ho z hz
  let F := scalarShiftEquiv b (polynomialReciprocalOutput p) (z+1-constantTerm p) ht
  let D := fun r => F.toLinearMap.comp (polynomialReciprocalTuple p r)
  apply descriptorTransport D A _ _ _ _ C.equivFun _ _ out hreach hobs
  · intro r v
    dsimp only [A, L]
    rw [polynomialMinimalPencil_normalized_coefficient p hp b hb hr ho hs B z hz ht r]
    simpa only [Matrix.toLin'_apply, Basis.equivFun_apply] using
      (LinearMap.toMatrix_mulVec_repr C C (D r) v).symm
  · have hd : (L.constant z).det ≠ 0 :=
      (polynomialMinimalPencil_constant_invertible_iff p hp b hb hr ho hs B z).mpr hz
    have hcol (j) : L.constant z j 0 = if j = 0 then constantTerm p - z else 0 := by
      dsimp only [L]
      rw [polynomialMinimalPencil_constant_blocks p hp b hb hr hs B z]
      simp only [Matrix.submatrix_apply, distinguishedIndexEquiv_symm_zero,
        ← distinguishedIndexEquiv_symm_eq_zero κ j]
      cases (distinguishedIndexEquiv κ).symm j <;> simp [Matrix.fromBlocks]
    funext i
    have h := congrArg (fun M => M i 0) (Matrix.nonsing_inv_mul (L.constant z)
      (isUnit_iff_ne_zero.mpr hd))
    simp only [Matrix.mul_apply,hcol,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true, Matrix.one_apply] at h
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hc, Basis.equivFun_self]
    simp only [eq_comm (a := 0) (b := i)]
    rw [← h, mul_comm, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz.symm), mul_one]

theorem existsNonconstant (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (hn : Nonconstant p) :
    ∃ L : Realization p, Minimal L ∧ (RealCoefficients p → RealPencil L) := by
  classical
  obtain ⟨b,hN,hb,hr,ho,hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hn
  obtain ⟨B,hB⟩ := exists_descriptorProjectedWord_basis (polynomialReciprocalTuple p) b
    (polynomialReciprocalOutput p) hb hr
  obtain ⟨S⟩ := polynomialCertificate p hp b hN hb hr ho hs B
  let z := constantTerm p - 1
  have hz : z ≠ constantTerm p := by simp [z]
  exact ⟨⟨_, polynomialMinimalPencil p hp b hb hr hs B, S⟩,
    ⟨z, hz, (polynomialMinimalPencil_constant_invertible_iff p hp b hb hr ho hs B z).mpr hz,
      canonicalMinimal p hp b hb hr ho hs B z hz⟩,
    fun hreal => polynomialMinimalPencil_coefficients_real p hp hreal b hN hb hr hs B hB⟩

#print axioms existsNonconstant

/-- A scalar polynomial uses the single distinguished coordinate. -/
theorem existsScalar (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (c : ℂ) (he : p = algebraMap ℂ (NCPolynomial k) c) :
    ∃ L : Realization p, Minimal L ∧ RealPencil L := by
  have hc : constantTerm p = c := by rw [he, constantTerm]; exact AlgHom.commutes _ _
  have hstar : star c = c := by
    rw [← hc, constantTerm_eq_freeCoefficients_nil]
    simpa using (hp.coefficient_reverse []).symm
  let P : Pencil k (Fintype.card (Fin 0)) :=
    ⟨fun _ _ => c, fun _ => 0, by ext; exact hstar, fun _ => Matrix.conjTranspose_zero⟩
  have hsc : P.schurDiagonalPolynomial -
      (P.schurRowPolynomial * (0 : Matrix (Fin 0) (Fin 0) (NCPolynomial k)) *
      P.schurColumnPolynomial) () () = p := by
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, sub_zero, he,
      Pencil.schurDiagonalPolynomial, Pencil.schurPolynomialMatrix, affinePolynomialMatrix_apply]
    simp [P, Pencil.schurIndexedConstant, Pencil.schurIndexedCoefficient, Algebra.smul_def]
  let S : P.PolynomialSchurRealization (κ := Fin 0) p :=
    ⟨0, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i, hsc⟩
  have singleton (i : Fin (Fintype.card (Fin 0)+1)) : i = 0 := by
    apply Fin.ext
    have h := i.isLt
    simp only [Fintype.card_fin] at h
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  have hconst : P.constant (c-1) = 1 := by
    ext i j
    rw [singleton i,singleton j]
    simp [Pencil.constant, P, distinguished]
  refine ⟨⟨0,P,S⟩, ?_, ⟨fun _ _ => hstar, fun _ _ _ => star_zero _⟩⟩
  refine ⟨c-1, by simp [hc], ?_, ?_⟩
  · change (P.constant (c-1)).det ≠ 0
    rw [hconst, Matrix.det_one]
    exact one_ne_zero
  · change DescriptorReachable _ (fun i => (P.constant (c-1))⁻¹ i 0) ∧ _
    rw [hconst, inv_one]
    constructor
    · intro W _ hw
      apply top_unique
      intro v _
      have h : v = v 0 • (fun i => (1 : InternalMatrix (Fintype.card (Fin 0))) i 0) := by
        funext i
        rw [singleton i]
        simp
      rw [h]
      exact W.smul_mem _ hw
    · intro W _ hw
      apply eq_bot_iff.mpr
      intro v hv
      have hz : v 0 = 0 := hw hv
      funext i
      rw [singleton i, hz]
      rfl

/-- Proposition 2.9. One witness simultaneously has all the required properties. -/
theorem minimalExists (p : NCPolynomial k) : Existence p := by
  intro hp
  by_cases hn : Nonconstant p
  · exact existsNonconstant p hp hn
  unfold Nonconstant at hn
  push_neg at hn
  obtain ⟨c,he⟩ := hn
  obtain ⟨L,hm,hr⟩ := existsScalar p hp c he
  exact ⟨L,hm,fun _ => hr⟩

#print axioms minimalExists
end PolynomialWigner.Paper45
