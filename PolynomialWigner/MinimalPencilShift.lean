import PolynomialWigner.OperatorMinimalPencil
import PolynomialWigner.ReciprocalInvariantSubspaces

/-! Explicit scalar-level constants and minimality under shifts for the
constructed polynomial pencil. -/
noncomputable section
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace PolynomialWigner

theorem constantTerm_eq_freeCoefficients_nil {k : ℕ} (p : NCPolynomial k) :
    constantTerm p = freeCoefficients p [] := by
  have he := evalStarAlgebra_eq_sum_coefficients p (fun _ : Fin k => (0 : ℂ))
  change constantTerm p = _ at he
  have hw (w : List (Fin k)) : (w.map (fun _ => (0 : ℂ))).prod = if w = [] then 1 else 0 := by
    cases w <;> simp
  simp only [hw, smul_ite, smul_zero, smul_eq_mul, mul_one] at he
  by_cases hz : freeCoefficients p [] = 0
  · simpa [Finset.sum_ite_eq', hz, Finsupp.mem_support_iff] using he
  · simpa [Finset.sum_ite_eq', hz, Finsupp.mem_support_iff] using he

section
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimalIndexedConstant_blocks (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    minimalIndexedConstant p b₀ hb hr B =
      Matrix.fromBlocks (fun _ _ : Unit => constantTerm p) 0 0
        (descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B) := by
  rw [minimalIndexedConstant, descriptorSchurBasis_metric _ _ _ hr hb hs B,
    constantTerm_eq_freeCoefficients_nil]
  ext i j
  rcases i with (_ | i) <;> rcases j with (_ | j)
  all_goals simp [Matrix.fromBlocks, firstCoordinateProjection, Matrix.one_apply]

theorem polynomialMinimalPencil_constant_blocks (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (z : ℂ) :
    (polynomialMinimalPencil p hp b₀ hb hr hs B).constant z =
      (Matrix.fromBlocks (fun _ _ : Unit => constantTerm p - z) 0 0
        (descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B)).submatrix
        (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
  change (minimalIndexedConstant p b₀ hb hr B).submatrix _ _ - z • distinguished _ = _
  rw [minimalIndexedConstant_blocks p b₀ hb hr hs B]
  ext i j
  have hi : (distinguishedIndexEquiv κ).symm i = Sum.inl () ↔ i = 0 :=
    distinguishedIndexEquiv_symm_eq_zero κ i
  have hj : (distinguishedIndexEquiv κ).symm j = Sum.inl () ↔ j = 0 :=
    distinguishedIndexEquiv_symm_eq_zero κ j
  rcases he : (distinguishedIndexEquiv κ).symm i with (_ | i') <;>
    rcases hf : (distinguishedIndexEquiv κ).symm j with (_ | j')
  all_goals simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.fromBlocks, distinguished, ← hi, ← hj, he, hf]

/-- Exact determinant identity (2.39) for the actual constructed minimal pencil. -/
theorem polynomialMinimalPencil_constant_det (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (z : ℂ) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).constant z).det =
      (descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B).det *
        (constantTerm p - z) := by
  rw [polynomialMinimalPencil_constant_blocks p hp b₀ hb hr hs B z,
    Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  simp [Matrix.det_unique, mul_comm]

/-- The only singular scalar constant level is precisely `p(0)`. -/
theorem polynomialMinimalPencil_constant_invertible_iff (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (z : ℂ) :
    ((polynomialMinimalPencil p hp b₀ hb hr hs B).constant z).det ≠ 0 ↔ z ≠ constantTerm p := by
  rw [polynomialMinimalPencil_constant_det p hp b₀ hb hr hs B z,
    mul_ne_zero_iff]
  have hd := descriptorAuxiliaryMetric_det_ne_zero _ _ _ hr ho hb hs B
  constructor
  · intro h
    exact (sub_ne_zero.mp h.2).symm
  · intro h
    exact ⟨hd, sub_ne_zero.mpr h.symm⟩

/-- The normalized coefficient tuple at every nonsingular scalar level is the
rank-one shifted reciprocal tuple from Lemma 2.8, in the very same state basis. -/
theorem minimalIndexed_normalized_coefficient (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) (z : ℂ) (hz : z ≠ constantTerm p)
    (ht : 1 - (z + 1 - constantTerm p) * polynomialReciprocalOutput p b₀ ≠ 0) (r : Fin k) :
    let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
    let F := scalarShiftEquiv b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht
    (minimalIndexedConstant p b₀ hb hr B - z • firstCoordinateProjection)⁻¹ *
      minimalIndexedCoefficient p b₀ hb hr B r =
      LinearMap.toMatrix B' B' (F.toLinearMap.comp (polynomialReciprocalTuple p r)) := by
  intro B' F
  let H := descriptorHankelMatrix (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B'
  let K := minimalIndexedConstant p b₀ hb hr B - z • firstCoordinateProjection
  let FM := LinearMap.toMatrix B' B' F.toLinearMap
  let FI := LinearMap.toMatrix B' B' F.symm.toLinearMap
  have hFI : FI = 1 - (z+1-constantTerm p) •
      (basisStateColumn B' b₀ * basisOutputRow B' (polynomialReciprocalOutput p)) := by
    have he : F.symm.toLinearMap = LinearMap.id -
        (z+1-constantTerm p) • (polynomialReciprocalOutput p).smulRight b₀ := by
      apply LinearMap.ext
      intro v
      simpa only [LinearEquiv.coe_coe, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul] using
        scalarShiftEquiv_symm_apply b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht v
    dsimp only [FI]
    rw [he, map_sub, map_smul, LinearMap.toMatrix_id, toMatrix_smulRight]
  have hF : FI * FM = 1 := by
    dsimp only [FI, FM]
    rw [← LinearMap.toMatrix_comp]
    have he : F.symm.toLinearMap.comp F.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact F.symm_apply_apply v
    rw [he, LinearMap.toMatrix_id]
  have hK : K = H * FI := by
    rw [hFI, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, descriptorHankelMatrix_mul_input _ _ _ hr hs B']
    have he : basisOutputRow B' (polynomialReciprocalOutput p) = firstCoordinateRow :=
      descriptorSchurBasis_output b₀ _ hb B
    rw [he, firstCoordinateRow_square]
    dsimp only [K, minimalIndexedConstant, H, B']
    rw [constantTerm_eq_freeCoefficients_nil]
    module
  have hd : H.det ≠ 0 := descriptorHankelMatrix_det_ne_zero _ _ _ hr ho hs B'
  have hright : K * (FM * H⁻¹) = 1 := by
    rw [hK, Matrix.mul_assoc, ← Matrix.mul_assoc FI FM, hF, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  change K⁻¹ * (H * LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)) = _
  rw [Matrix.inv_eq_right_inv hright, Matrix.mul_assoc,
    ← Matrix.mul_assoc H⁻¹ H, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
  exact (LinearMap.toMatrix_comp B' B' B' F.toLinearMap (polynomialReciprocalTuple p r)).symm

/-- All nonsingular shifted reciprocal tuples retain both minimality properties.
This is proved from the constructed descriptor, rather than assumed at each level. -/
theorem polynomialReciprocal_shift_minimal (p : NCPolynomial k)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (z : ℂ) (hz : z ≠ constantTerm p) :
    ∃ ht : 1 - (z+1-constantTerm p) * polynomialReciprocalOutput p b₀ ≠ 0,
      let F := scalarShiftEquiv b₀ (polynomialReciprocalOutput p) (z+1-constantTerm p) ht
      DescriptorReachable (fun r => F.toLinearMap.comp (polynomialReciprocalTuple p r))
        ((constantTerm p-z)⁻¹ • b₀) ∧
      Observable (fun r => F.toLinearMap.comp (polynomialReciprocalTuple p r)) (polynomialReciprocalOutput p) := by
  have he : 1 - (z+1-constantTerm p) * polynomialReciprocalOutput p b₀ = constantTerm p-z := by rw [hb]; ring
  have ht : 1 - (z+1-constantTerm p) * polynomialReciprocalOutput p b₀ ≠ 0 := by
    rw [he]
    exact sub_ne_zero.mpr hz.symm
  refine ⟨ht, ?_, (scalarShift_observable_iff _ _ _ _ ht).mpr ho⟩
  have hh := (scalarShift_descriptor_reachable_iff (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) (z+1-constantTerm p) ht).mpr hr
  rwa [he] at hh

end
end PolynomialWigner
