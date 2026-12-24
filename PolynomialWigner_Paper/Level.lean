import PolynomialWigner_Paper.LoopBridge
import PolynomialWigner.AffinePolynomialInverse

/-! Lemma 2.7 for a fixed, arbitrary polynomial Schur realization. -/
noncomputable section
namespace PolynomialWigner.Paper45
open scoped Matrix
set_option maxHeartbeats 1200000
variable {k d : ℕ} {p : NCPolynomial k}

theorem distinguishedAction (x : Fin (d+1) → ℂ) :
    distinguished d *ᵥ x = x 0 • Pi.single 0 1 := by
  funext i
  by_cases h : i = 0
  · subst i
    simp [Matrix.mulVec, dotProduct, distinguished, Pi.single_apply]
  · simp [Matrix.mulVec, dotProduct, distinguished, h, Pi.single_apply]

theorem constantVector (L : Realization p) :
    ∃ v, v 0 = 1 ∧ L.P.K₀ *ᵥ v = constantTerm p • Pi.single 0 1 := by
  let P := L.P
  let e := distinguishedIndexEquiv (Fin L.d)
  let U := Matrix.fromRows (1 : Matrix Unit Unit (NCPolynomial k))
    (-(L.S.inversePolynomial * P.schurColumnPolynomial))
  let f : Matrix Unit Unit (NCPolynomial k) := fun _ _ => p
  have hU : P.schurPolynomialMatrix * U = Matrix.fromRows f 0 := by
    have hb : Matrix.fromBlocks P.schurPolynomialMatrix.toBlocks₁₁ P.schurRowPolynomial
        P.schurColumnPolynomial P.schurAuxiliaryPolynomial = P.schurPolynomialMatrix := by
      rw [← P.schurPolynomialMatrix_auxiliary]
      exact Matrix.fromBlocks_toBlocks _
    unfold U
    rw [← hb, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show P.schurAuxiliaryPolynomial * L.S.inversePolynomial = 1 from L.S.auxiliary_mul_inverse,
      Matrix.one_mul, add_neg_cancel, ← sub_eq_add_neg]
    ext i j
    cases i with
    | inl i => cases i; cases j; exact L.S.schur
    | inr i => rfl
  let X : Fin k → ℂ := fun _ => 0
  have he := congrArg (fun A => evalAlgebraMatrix A X) hU
  dsimp only [Pencil.schurPolynomialMatrix, X] at he
  rw [evalAlgebraMatrix_mul, affinePolynomialMatrix_constant] at he
  let v := fun i => evalAlgebraMatrix U X i ()
  refine ⟨v ∘ e.symm, ?_, ?_⟩
  · change FreeAlgebra.lift ℂ X ((1 : Matrix Unit Unit (NCPolynomial k)) () ()) = 1
    simp
  · funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change (P.K₀ *ᵥ (v ∘ e.symm)) (e i) = _
    have hx : (P.K₀ *ᵥ (v ∘ e.symm)) (e i) =
        (P.schurIndexedConstant * evalAlgebraMatrix U X) i () := by
      change _ = (P.K₀.submatrix e e *ᵥ v) i
      rw [Matrix.submatrix_mulVec_equiv]
      rfl
    rw [hx, he]
    cases i with
    | inl j =>
      cases j
      have h0 : e (Sum.inl ()) = 0 := rfl
      rw [Pi.smul_apply, h0, Pi.single_eq_same, smul_eq_mul, mul_one]
      rfl
    | inr j =>
      have hn : e (Sum.inr j) ≠ 0 := fun h => Sum.inr_ne_inl (e.injective
        (show e (Sum.inr j) = e (Sum.inl ()) from h))
      rw [Pi.smul_apply, Pi.single_eq_of_ne hn, smul_zero]
      exact map_zero (FreeAlgebra.lift ℂ X)


theorem constantInverseEntry (L : Realization p) (t : ℂ)
    (ht : t ≠ constantTerm p) (hu : IsUnit (L.P.constant t).det) :
    (L.P.constant t)⁻¹ 0 0 = (constantTerm p - t)⁻¹ := by
  obtain ⟨v,h1,hv⟩ := constantVector L
  have h : L.P.constant t *ᵥ v = (constantTerm p - t) • Pi.single 0 1 := by
    rw [Pencil.constant, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc,
      distinguishedAction, h1, one_smul, hv, sub_smul]
  have h' := congrArg (fun x => (L.P.constant t)⁻¹ *ᵥ x) h
  dsimp only at h'
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_single_one] at h'
  have he := congrFun h' 0
  rw [h1, Pi.smul_apply, smul_eq_mul] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht.symm)
  rw [mul_inv_cancel₀ (sub_ne_zero.mpr ht.symm)]
  exact he.symm

/-- Lemma 2.7. The determinant and both minimality conditions hold at every allowed level. -/
theorem levelInvariant (L : Realization p) (h : Minimal L) (z : ℂ) (hz : z ≠ constantTerm p) :
    (L.P.constant z).det ≠ 0 ∧
    let A := fun r => Matrix.toLin' ((L.P.constant z)⁻¹ * L.P.K r)
    let b := fun i => (L.P.constant z)⁻¹ i 0
    DescriptorReachable A b ∧ Observable A (LinearMap.proj 0) := by
  obtain ⟨t,ht,hu,hr,ho⟩ := h
  let M := L.P.constant t
  let B := L.P.constant z
  let b := fun i => M⁻¹ i 0
  let c : (Fin (Fintype.card (Fin L.d)+1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  have hb : M *ᵥ b = Pi.single 0 1 := by
    have he : b = M⁻¹ *ᵥ Pi.single 0 1 := (Matrix.mulVec_single_one _ _).symm
    rw [he,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hm,Matrix.one_mulVec]
  have hden : 1 - (z-t) * c b ≠ 0 := by
    have h0 : c b = (constantTerm p - t)⁻¹ := constantInverseEntry L t ht hm
    rw [h0, ← div_eq_mul_inv, one_sub_div (sub_ne_zero.mpr ht.symm)]
    apply div_ne_zero _ (sub_ne_zero.mpr ht.symm)
    simpa [sub_sub_sub_cancel_right] using sub_ne_zero.mpr hz.symm
  let T := scalarShiftEquiv b c (z-t) hden
  have hfac (x) : B *ᵥ x = M *ᵥ (T.symm x) := by
    unfold T
    rw [scalarShiftEquiv_symm_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, hb]
    unfold B M Pencil.constant
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
      distinguishedAction, smul_smul, smul_smul]
    change _ = _ - ((z-t) * x 0) • _
    rw [sub_mul, sub_smul, sub_sub_sub_cancel_right]
  have hinj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hm)
  have hinjB : Function.Injective B.mulVec := by
    intro x y hxy
    rw [hfac,hfac] at hxy
    exact T.symm.injective (hinj hxy)
  have hB := (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hinjB)
  have hinv (x) : B⁻¹ *ᵥ x = T (M⁻¹ *ᵥ x) := by
    apply hinjB
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec, hfac,
      LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hm, Matrix.one_mulVec]
  have hA : (fun r => Matrix.toLin' (B⁻¹ * L.P.K r)) =
      fun r => T.toLinearMap.comp (Matrix.toLin' (M⁻¹ * L.P.K r)) := by
    funext r
    apply LinearMap.ext
    intro x
    change (B⁻¹ * L.P.K r) *ᵥ x = T ((M⁻¹ * L.P.K r) *ᵥ x)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv]
  have hu' : (fun i => B⁻¹ i 0) = (1 - (z-t) * c b)⁻¹ • b := by
    have he := hinv (Pi.single 0 1)
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
    change (fun i => B⁻¹ i 0) = T b at he
    rw [he]
    unfold T
    rw [scalarShiftEquiv_apply]
    have hc : 1 + (z-t) / (1-(z-t)*c b) * c b = (1-(z-t)*c b)⁻¹ := by
      field_simp
    rw [← hc, add_smul, one_smul]
  refine ⟨isUnit_iff_ne_zero.mp hB,?_⟩
  change DescriptorReachable (fun r => Matrix.toLin' (B⁻¹ * L.P.K r)) (fun i => B⁻¹ i 0) ∧
    Observable (fun r => Matrix.toLin' (B⁻¹ * L.P.K r)) c
  rw [hA,hu']
  exact ⟨(scalarShift_descriptor_reachable_iff _ b c _ hden).mpr hr,
    (scalarShift_observable_iff _ b c _ hden).mpr ho⟩

#print axioms levelInvariant
end PolynomialWigner.Paper45
