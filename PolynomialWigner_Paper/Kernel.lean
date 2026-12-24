import PolynomialWigner_Paper.Level
import PolynomialWigner.Reciprocal

/-! Lemma 2.8 uses the actual auxiliary inverse and observability of the given pencil. -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
set_option maxHeartbeats 1200000
variable {k : ℕ} {p : NCPolynomial k}

theorem nilpotentMatrixKernel {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Fin k → Matrix ι ι ℂ) (n : ℕ) (hn : JointlyNilpotentAt A n) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ r, A r *ᵥ v = 0 := by
  let B := fun r => Matrix.toLin' (A r)
  have he (w) : wordProduct B w = Matrix.toLin' (wordProduct A w) := by
    induction w with
    | nil => exact Matrix.toLin'_one.symm
    | cons i w ih =>
      change B i * wordProduct B w = Matrix.toLin' (A i * wordProduct A w)
      rw [ih, Matrix.toLin'_mul]
      rfl
  have hb : JointlyNilpotentAt B n := by
    intro w hw
    rw [he, hn w hw, map_zero]
  exact exists_common_kernel_of_jointlyNilpotentAt B n hb

theorem auxiliaryKernel (L : Realization p) [Nonempty (Fin L.d)] :
    ∃ v : Fin L.d → ℂ, v ≠ 0 ∧ ∀ r, L.P.schurAuxiliaryCoefficient r *ᵥ v = 0 := by
  let A := L.P.schurAuxiliaryConstant
  let B := L.P.schurAuxiliaryCoefficient
  let Q := L.S.inversePolynomial
  have h := affine_polynomial_inverse_constant A B Q L.S.auxiliary_mul_inverse L.S.inverse_mul_auxiliary
  obtain ⟨n,hn⟩ := affine_polynomial_inverse_jointlyNilpotent A B Q
    L.S.auxiliary_mul_inverse L.S.inverse_mul_auxiliary
  obtain ⟨v,hv,hz⟩ := nilpotentMatrixKernel _ n hn
  refine ⟨v,hv,fun r => ?_⟩
  have hx := congrArg (fun x => A *ᵥ x) (hz r)
  dsimp only at hx
  rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.1, Matrix.one_mul, Matrix.mulVec_zero] at hx

theorem kernelOutput (L : Realization p) (h : Minimal L)
    (w : Fin (Fintype.card (Fin L.d)+1) → ℂ) (hw : w ≠ 0)
    (hK : ∀ r, L.P.K r *ᵥ w = 0) : w 0 ≠ 0 := by
  obtain ⟨t,_,_,_,ho⟩ := h
  apply observable_common_kernel_output_ne_zero _ _ ho hw
  intro r
  change ((L.P.constant t)⁻¹ * L.P.K r) *ᵥ w = 0
  rw [← Matrix.mulVec_mulVec, hK, Matrix.mulVec_zero]

theorem noCommonKernel (L : Realization p) (h : Minimal L) (hn : Nonconstant p)
    (w : Fin (Fintype.card (Fin L.d)+1) → ℂ) (hK : ∀ r, L.P.K r *ᵥ w = 0) : w = 0 := by
  by_contra hw
  have hw0 := kernelOutput L h w hw hK
  let e := distinguishedIndexEquiv (Fin L.d)
  cases isEmpty_or_nonempty (Fin L.d) with
  | inl hem =>
    have hsing (i : Fin (Fintype.card (Fin L.d)+1)) : i = 0 := by
      obtain ⟨i,rfl⟩ := e.surjective i
      cases i with
      | inl u => cases u; rfl
      | inr i => exact isEmptyElim i
    have hk (r) : L.P.K r 0 0 = 0 := by
      have hz := congrFun (hK r) 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0] at hz
      · exact (mul_eq_zero.mp hz).resolve_right hw0
      · exact fun i _ hi => (hi (hsing i)).elim
      · simp
    apply hn (L.P.K₀ 0 0)
    refine L.S.schur.symm.trans ?_
    rw [Matrix.mul_apply, Fintype.sum_empty, sub_zero,
      Pencil.schurDiagonalPolynomial, Pencil.schurPolynomialMatrix, affinePolynomialMatrix_apply]
    change L.P.K₀ 0 0 • (1 : NCPolynomial k) - ∑ r, L.P.K r 0 0 • FreeAlgebra.ι ℂ r = _
    simp [hk, Algebra.smul_def]
  | inr hne =>
    obtain ⟨v,hv,hz⟩ := auxiliaryKernel L
    let V := Sum.elim (fun _ : Unit => (0 : ℂ)) v
    let x := V ∘ e.symm
    have hx : x ≠ 0 := by
      intro h0
      apply hv
      funext i
      simpa [x,V] using congrFun h0 (e (Sum.inr i))
    have hx0 : x 0 = 0 := rfl
    apply kernelOutput L h x hx _ hx0
    intro r
    let A := L.P.K r
    have haux (i : Fin L.d) : (A *ᵥ x) (e (Sum.inr i)) = 0 := by
      have he := congrFun (Matrix.submatrix_mulVec_equiv A V e e) (Sum.inr i)
      change _ = (A *ᵥ x) (e (Sum.inr i)) at he
      rw [← he]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, V, Sum.elim_inl,
        Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
      exact congrFun (hz r) i
    have hex : A *ᵥ x = Pi.single 0 ((A *ᵥ x) 0) := by
      funext i
      obtain ⟨i,rfl⟩ := e.surjective i
      cases i with
      | inl u => cases u; rw [show e (Sum.inl ()) = 0 from rfl, Pi.single_eq_same]
      | inr i =>
        have hi : e (Sum.inr i) ≠ 0 := fun a => Sum.inr_ne_inl
          (e.injective (show e (Sum.inr i) = e (Sum.inl ()) from a))
        rw [haux,Pi.single_eq_of_ne hi]
    have hstar : star w ᵥ* A = 0 := by
      have he := congrArg star (hK r)
      rwa [Matrix.star_mulVec, L.P.hermitian, star_zero] at he
    have hdot : star w ⬝ᵥ (A *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, hstar, zero_dotProduct]
    rw [hex, dotProduct_single] at hdot
    have ha := (mul_eq_zero.mp hdot).resolve_left (star_ne_zero.mpr hw0)
    exact hex.trans (by rw [ha, Pi.single_zero])

#print axioms noCommonKernel
end PolynomialWigner.Paper45
