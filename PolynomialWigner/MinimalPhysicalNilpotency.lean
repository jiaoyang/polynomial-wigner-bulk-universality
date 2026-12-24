import PolynomialWigner.MinimalPhysicalFock
import PolynomialWigner.PositiveWordNilpotency

/-! The actual auxiliary limit of the minimal physical Dyson branch has a
jointly nilpotent coefficient tuple. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minimalFockSchurRealization_limit_jointlyNilpotent
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    JointlyNilpotentAt (fun r => S.limit * P.K r) (freeDegree p + 1) := by
  intro S P
  let D₀ := descriptorAuxiliaryMetric (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B
  let Γ := fun r => LinearMap.toMatrix B B
    (descriptorAuxiliaryTuple (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hb r)
  let T := ∑ r, matrixScalarTensor (Γ r) (Fock.semicircular r)
  let G := finiteGeometricSum T (freeDegree p)
  let φ := (Fock.expectation (k := k)).toLinearMap
  let Q := φ.mapMatrix (minimalOperatorAuxiliaryInverse p b₀ hb hr B Fock.semicircular)
  let K := minimalIndexedCoefficient p b₀ hb hr B
  have hΓ : JointlyNilpotentAt Γ (freeDegree p) := by
    dsimp only [Γ]
    rw [polynomialReciprocal_auxiliaryTuple]
    exact jointlyNilpotent_toMatrix _ B _
      (descriptorAuxiliaryTuple_jointlyNilpotent (polynomialMinimalTuple p) b₀
        (polynomialReciprocalOutput p) hb hN (freeDegree p) (polynomialMinimalTuple_jointlyNilpotent p))
  have hD : D₀.det ≠ 0 := descriptorAuxiliaryMetric_det_ne_zero _ _ _ hr ho hb hs B
  have hQ : Q = φ.mapMatrix G * D₀⁻¹ := by
    exact linearMap_matrixTensor_right φ G D₀⁻¹
  have hcoeff (r : Fin k) : (K r).toBlocks₂₂ = D₀ * Γ r := by
    ext i j
    exact descriptorSchurBasis_auxiliary_coefficient _ _ _ hr hb hs B r i j
  have haux : JointlyNilpotentAt (fun r => Q * (K r).toBlocks₂₂) (freeDegree p) := by
    have he (r : Fin k) : Q * (K r).toBlocks₂₂ = φ.mapMatrix G * Γ r := by
      rw [hQ, hcoeff, Matrix.mul_assoc, ← Matrix.mul_assoc D₀⁻¹ D₀,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), Matrix.one_mul]
    simp_rw [he]
    exact averaged_geometric_jointlyNilpotent Γ Fock.semicircular φ (freeDegree p) hΓ
  have hbig := jointlyNilpotent_lower_blocks (fun r => Q * (K r).toBlocks₂₂)
    (fun r => Q * (K r).toBlocks₂₁) (freeDegree p) haux
  have hlim : S.limit = (Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 Q).submatrix
      (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    ext i j
    change Fock.expectation ((Matrix.fromBlocks 0 0 0
      (minimalOperatorAuxiliaryInverse p b₀ hb hr B Fock.semicircular))
      ((distinguishedIndexEquiv κ).symm i) ((distinguishedIndexEquiv κ).symm j)) = _
    rcases he : (distinguishedIndexEquiv κ).symm i with (i' | i') <;>
      rcases hf : (distinguishedIndexEquiv κ).symm j with (j' | j')
    all_goals simp [Matrix.submatrix_apply, he, hf, Matrix.fromBlocks, Q, φ,
      LinearMap.mapMatrix_apply]
  have hprod (r : Fin k) : S.limit * P.K r =
      (Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0
        (Q * (K r).toBlocks₂₁) (Q * (K r).toBlocks₂₂)).submatrix
          (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm := by
    rw [hlim]
    change _ * (K r).submatrix _ _ = _
    rw [Matrix.submatrix_mul_equiv]
    have hinner : Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 Q * K r =
        Matrix.fromBlocks 0 0 (Q * (K r).toBlocks₂₁) (Q * (K r).toBlocks₂₂) := by
      conv_lhs => rhs; rw [← Matrix.fromBlocks_toBlocks (K r)]
      simp [Matrix.fromBlocks_multiply]
    rw [hinner]
  simp_rw [hprod]
  exact jointlyNilpotent_submatrix_equiv _ (distinguishedIndexEquiv κ).symm _ hbig

end PolynomialWigner
