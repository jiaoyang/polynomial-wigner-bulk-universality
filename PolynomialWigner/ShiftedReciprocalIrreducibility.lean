import PolynomialWigner.ReciprocalPolynomialIrreducibility
import PolynomialWigner.MinimalPencilShift
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-! Scalar shifts of the canonical minimal reciprocal are conjugate to the
feedback realization of the normalized shifted polynomial. -/
noncomputable section
namespace PolynomialWigner

section Transport
variable {𝕜 ι V U : Type*} [Field 𝕜] [Fintype ι]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup U] [Module 𝕜 U]

theorem tupleIrreducible_of_equiv_intertwine
    (A : ι → Module.End 𝕜 V) (B : ι → Module.End 𝕜 U)
    (e : V ≃ₗ[𝕜] U) (he : ∀ i v, e (A i v) = B i (e v))
    (hA : TupleIrreducible A) : TupleIrreducible B := by
  intro W hW
  have hi : TupleInvariant A (W.comap e.toLinearMap) := by
    intro i v hv
    change e (A i v) ∈ W
    rw [he]
    exact hW i (e v) hv
  rcases hA _ hi with hb | ht
  · left
    apply le_antisymm _ bot_le
    intro u hu
    have hv : e.symm u ∈ W.comap e.toLinearMap := by simpa using hu
    rw [hb] at hv
    have hv0 : e.symm u = 0 := hv
    have h := congrArg e hv0
    simpa using h
  · right
    apply top_unique
    intro u _
    have hv : e.symm u ∈ W.comap e.toLinearMap := by rw [ht]; trivial
    simpa using hv

theorem observable_smul_output (A : ι → Module.End 𝕜 V) (c : V →ₗ[𝕜] 𝕜)
    (a : 𝕜) (ha : a ≠ 0) (ho : Observable A c) : Observable A (a • c) := by
  intro W hW hker
  apply ho W hW
  intro v hv
  have hh := hker hv
  change a * c v = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left ha

end Transport

section Polynomial
variable {k : ℕ}

theorem normalized_shift_nilpotentFMPolynomial (p : NCPolynomial k) (z : ℂ)
    (hz : z ≠ constantTerm p) :
    nilpotentFMPolynomial (polynomialMinimalTuple p) (polynomialMinimalInput p)
      ((constantTerm p-z)⁻¹ • polynomialMinimalOutput p) (freeDegree p)
      (polynomialMinimalTuple_jointlyNilpotent p) =
      (constantTerm p-z)⁻¹ • (p-algebraMap ℂ (NCPolynomial k) z) := by
  have hd : constantTerm p-z ≠ 0 := sub_ne_zero.mpr hz.symm
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Fin k)).injective
  apply Finsupp.ext
  intro w
  change List (Fin k) at w
  change freeCoefficients (nilpotentFMPolynomial _ _ _ _ _) w = _
  rw [freeCoefficients_nilpotentFMPolynomial]
  change _ = (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    ((constantTerm p-z)⁻¹ • (p-algebraMap ℂ (NCPolynomial k) z))) w
  simp only [map_smul,map_sub,Finsupp.smul_apply,Finsupp.sub_apply]
  change _ = (constantTerm p-z)⁻¹ * (freeCoefficients p w-
    freeCoefficients (algebraMap ℂ (NCPolynomial k) z) w)
  rw [freeCoefficients_algebraMap]
  by_cases hw : w=[]
  · subst w
    simp only [wordSeriesUnit,fmWordSeries,fmWordState,map_zero,add_zero,
      Finsupp.single_eq_same]
    rw [← constantTerm_eq_freeCoefficients_nil,inv_mul_cancel₀ hd]
  · have hunit : wordSeriesUnit w=0 := by cases w <;> simp_all [wordSeriesUnit]
    simp only [hunit,zero_add,fmWordSeries,LinearMap.smul_apply,smul_eq_mul]
    change _ = (constantTerm p-z)⁻¹ * (freeCoefficients p w-Finsupp.single [] z w)
    simp only [Finsupp.single_apply,if_neg (Ne.symm hw),sub_zero]
    exact congrArg ((constantTerm p-z)⁻¹ * ·) (polynomialMinimal_fmWordSeries p w hw)

theorem normalized_shift_feedback_irreducible (p : NCPolynomial k) (z : ℂ)
    (hz : z ≠ constantTerm p) (hi : Irreducible (p-algebraMap ℂ (NCPolynomial k) z)) :
    TupleIrreducible (feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p)
      ((constantTerm p-z)⁻¹ • polynomialMinimalOutput p)) := by
  have hd : constantTerm p-z ≠ 0 := sub_ne_zero.mpr hz.symm
  apply feedbackTuple_irreducible_of_irreducible_nilpotentFMPolynomial _ _ _
    (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p)
    (polynomialMinimalTuple_reachable p)
    (observable_smul_output _ _ _ (inv_ne_zero hd) (polynomialMinimalTuple_observable p))
  rw [normalized_shift_nilpotentFMPolynomial p z hz,Algebra.smul_def]
  exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero hd)).map
    (algebraMap ℂ (NCPolynomial k)))).mpr hi

/-- The actual rank-one shift is conjugate to feedback by the normalized
shifted output.  The original nilpotent tuple is retained. -/
theorem polynomialReciprocal_shift_conjugate (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1) (z : ℂ)
    (ht : 1-(z+1-constantTerm p)*polynomialReciprocalOutput p b₀ ≠ 0)
    (r : Fin k) (v : PolynomialMinimalState p) :
    let F := scalarShiftEquiv b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht
    F (feedbackTuple (polynomialMinimalTuple p) (polynomialMinimalInput p)
      ((constantTerm p-z)⁻¹ • polynomialMinimalOutput p) r v) =
      (F.toLinearMap.comp (polynomialReciprocalTuple p r)) (F v) := by
  intro F
  have hc : polynomialMinimalOutput p b₀ = -1 := by
    change -polynomialMinimalOutput p b₀ = 1 at hb
    linear_combination -hb
  have he : 1-(z+1-constantTerm p)*polynomialReciprocalOutput p b₀ =
      constantTerm p-z := by rw [hb]; ring
  have hd : constantTerm p-z ≠ 0 := by rwa [he] at ht
  have hNF : polynomialMinimalTuple p r (F v) = polynomialMinimalTuple p r v := by
    simp only [F,scalarShiftEquiv_apply,map_add,map_smul,hN r,smul_zero,add_zero]
  have hcF : polynomialMinimalOutput p (F v) =
      (constantTerm p-z)⁻¹ * polynomialMinimalOutput p v := by
    have hscalar : 1+(z+1-constantTerm p)/(constantTerm p-z) =
        (constantTerm p-z)⁻¹ := by field_simp
    rw [show F v = v+((z+1-constantTerm p)/(constantTerm p-z)*
      polynomialReciprocalOutput p v) • b₀ by simp only [F,scalarShiftEquiv_apply,he]]
    rw [map_add,map_smul,hc]
    change polynomialMinimalOutput p v +
      ((z+1-constantTerm p)/(constantTerm p-z)*(-polynomialMinimalOutput p v))*(-1) = _
    calc
      _ = (1+(z+1-constantTerm p)/(constantTerm p-z))*polynomialMinimalOutput p v := by ring
      _ = _ := by rw [hscalar]
  change F _ = F _
  apply F.injective
  simp only [polynomialReciprocalTuple,feedbackTuple,LinearMap.sub_apply,
    LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hNF,hcF]

/-- Irreducibility of the literal scalar polynomial level implies irreducibility
of the shifted reciprocal used by the canonical minimal pencil. -/
theorem polynomialReciprocal_shift_irreducible (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1) (z : ℂ) (hz : z ≠ constantTerm p)
    (ht : 1-(z+1-constantTerm p)*polynomialReciprocalOutput p b₀ ≠ 0)
    (hi : Irreducible (p-algebraMap ℂ (NCPolynomial k) z)) :
    TupleIrreducible (fun r =>
      (scalarShiftEquiv b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht).toLinearMap.comp
        (polynomialReciprocalTuple p r)) :=
  tupleIrreducible_of_equiv_intertwine _ _ _
    (polynomialReciprocal_shift_conjugate p b₀ hN hb z ht)
    (normalized_shift_feedback_irreducible p z hz hi)

end Polynomial
end PolynomialWigner
