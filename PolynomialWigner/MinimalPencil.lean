import PolynomialWigner.MinimalSchurAssembly
import PolynomialWigner.Woodbury

/-! The actual Hermitian pencil assembled from the constructed minimal state space. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

@[simp] theorem unitMatrixAmplification_mul {η : Type*} [Fintype η]
    (M Q : Matrix η η ℂ) : unitMatrixAmplification (M * Q) =
      unitMatrixAmplification M * unitMatrixAmplification Q := by
  ext ⟨u,i⟩ ⟨v,j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

theorem kronecker_conjTranspose' {a b u v : Type*}
    (M : Matrix a b ℂ) (Q : Matrix u v ℂ) :
    (Matrix.kronecker M Q).conjTranspose = Matrix.kronecker M.conjTranspose Q.conjTranspose := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.kronecker, Matrix.kroneckerMap, Matrix.conjTranspose_apply, mul_comm]

/-- The constructed minimal reciprocal realization yields the polynomial's
resolvent at every finite Hermitian matrix substitution. -/
theorem polynomialMinimal_metric_resolvent {k N : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (B : Basis κ ℂ (PolynomialMinimalState p)) (b₀ : PolynomialMinimalState p)
    (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r)
    (z : ℂ) (hz : z.im ≠ 0) :
    let H := descriptorHankelMatrix (polynomialReciprocalTuple p) b₀
      (polynomialReciprocalOutput p) hr B
    let C := Matrix.kronecker (basisOutputRow B (polynomialReciprocalOutput p))
      (1 : Matrix (Fin N) (Fin N) ℂ)
    let L := Matrix.kronecker H (1 : Matrix (Fin N) (Fin N) ℂ) *
      (1 - ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialReciprocalTuple p r)) (X r)) -
      (z + 1 - freeCoefficients p []) • (C.conjTranspose * C)
    L.det ≠ 0 ∧ C * L⁻¹ * C.conjTranspose =
      unitMatrixAmplification ((evalMatrix p X - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) := by
  intro H C L
  let K := Matrix.kronecker H (1 : Matrix (Fin N) (Fin N) ℂ)
  let Ki := Matrix.kronecker H⁻¹ (1 : Matrix (Fin N) (Fin N) ℂ)
  let T := ∑ r, Matrix.kronecker (LinearMap.toMatrix B B (polynomialMinimalTuple p r)) (X r)
  let G := finiteGeometricSum T (freeDegree p)
  let W := ∑ r, Matrix.kronecker (basisStateColumn B (polynomialMinimalInput p r)) (X r)
  let b := Matrix.kronecker (basisStateColumn B b₀) (1 : Matrix (Fin N) (Fin N) ℂ)
  let f := unitMatrixAmplification (evalMatrix p X) + (1 - freeCoefficients p []) • 1
  let Q := unitMatrixAmplification ((evalMatrix p X - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹)
  have hd : H.det ≠ 0 := descriptorHankelMatrix_det_ne_zero _ _ _ hr ho hs B
  have hK : K * Ki = 1 := by
    dsimp only [K, Ki]
    rw [kronecker_mul', Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
    exact Matrix.one_kronecker_one
  have hKi : Ki * K = 1 := by
    dsimp only [K, Ki]
    rw [kronecker_mul', Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
    exact Matrix.one_kronecker_one
  have hKb : K * b = C.conjTranspose := by
    dsimp only [K, b, C]
    rw [kronecker_mul', descriptorHankelMatrix_mul_input _ _ _ hr hs B, Matrix.one_mul,
      kronecker_conjTranspose', Matrix.conjTranspose_one]
  have hG := polynomialMinimal_amplified_inverse p B X
  change (1 - T) * G = 1 ∧ G * (1 - T) = 1 at hG
  have hTb : T * b = 0 := polynomialMinimal_amplified_common_kernel p B b₀ hN X
  have hGb : G * b = b := by
    calc
      G * b = G * ((1 - T) * b) := by rw [Matrix.sub_mul, Matrix.one_mul, hTb, sub_zero]
      _ = b := by rw [← Matrix.mul_assoc, hG.2, Matrix.one_mul]
  have hCb : C * b = 1 := basisOutputRow_amplified_normalized B _ b₀ hb
  have hf : f = 1 - C * G * W := (polynomialMinimal_normalized_transfer p B X).symm
  have hQ : (f - (z + 1 - freeCoefficients p []) • 1) * Q = 1 := by
    have he : f - (z + 1 - freeCoefficients p []) • 1 =
        unitMatrixAmplification (evalMatrix p X - z • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      dsimp [f]
      rw [map_sub, map_smul, unitMatrixAmplification_one]
      module
    rw [he]
    dsimp [Q]
    rw [← unitMatrixAmplification_mul, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hermitian_shift_det_ne_zero _ (hp N X hX) z hz)),
      unitMatrixAmplification_one]
  have hh := metric_feedback_resolvent K Ki T G W b C f Q
    (z + 1 - freeCoefficients p []) hK hKi hKb hG.1 hGb hCb hf hQ
  have hA := polynomialReciprocal_amplified_feedback p B X
  change _ = T + W * C at hA
  rw [← hA] at hh
  exact hh

section DistinguishedCoordinates
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def firstCoordinateRow : Matrix Unit (Unit ⊕ κ) ℂ :=
  fun _ j => if j = Sum.inl () then 1 else 0

def firstCoordinateProjection : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ :=
  fun i j => if i = Sum.inl () ∧ j = Sum.inl () then 1 else 0

theorem firstCoordinateRow_square :
    (firstCoordinateRow (κ := κ)).conjTranspose * firstCoordinateRow = firstCoordinateProjection := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    firstCoordinateRow, firstCoordinateProjection]
  split_ifs <;> simp_all

theorem firstCoordinateProjection_hermitian :
    (firstCoordinateProjection (κ := κ)).conjTranspose = firstCoordinateProjection := by
  rw [← firstCoordinateRow_square, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem firstCoordinateRow_compression {N : ℕ}
    (M : Matrix ((Unit ⊕ κ) × Fin N) ((Unit ⊕ κ) × Fin N) ℂ) (i j : Fin N) :
    (Matrix.kronecker (firstCoordinateRow (κ := κ)) (1 : Matrix (Fin N) (Fin N) ℂ) * M *
      (Matrix.kronecker (firstCoordinateRow (κ := κ)) (1 : Matrix (Fin N) (Fin N) ℂ)).conjTranspose)
      ((),i) ((),j) = M (Sum.inl (),i) (Sum.inl (),j) := by
  simp [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap, firstCoordinateRow,
    Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

theorem descriptorSchurBasis_output {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1) (B : Basis κ ℂ (LinearMap.ker c)) :
    basisOutputRow (descriptorSchurBasis b c hb B) c = firstCoordinateRow := by
  ext u j
  rcases j with (_ | j)
  · simp [basisOutputRow, firstCoordinateRow, hb]
  · have hj : c (B j) = 0 := (B j).property
    simp [basisOutputRow, firstCoordinateRow, hj]

/-- Fixed coefficient matrices of the minimal Hermitian pencil, numbered with
its physical coordinate first. -/
def metricCoordinatePencil {k : ℕ} (H : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ)
    (A : Fin k → Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (a : ℂ)
    (hH : H.conjTranspose = H) (hA : ∀ r, (H * A r).conjTranspose = H * A r)
    (ha : star a = a) : Pencil k (Fintype.card κ) where
  K₀ := (H + (a - 1) • firstCoordinateProjection).submatrix
    (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm
  K r := (H * A r).submatrix (distinguishedIndexEquiv κ).symm (distinguishedIndexEquiv κ).symm
  hermitian₀ := by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      hH, firstCoordinateProjection_hermitian, star_sub, star_one, ha]
  hermitian r := by rw [Matrix.conjTranspose_submatrix, hA r]

theorem metricCoordinatePencil_evaluate {k N : ℕ}
    (H : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ)
    (A : Fin k → Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℂ) (a : ℂ)
    (hH : H.conjTranspose = H) (hA : ∀ r, (H * A r).conjTranspose = H * A r)
    (ha : star a = a) (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    (metricCoordinatePencil H A a hH hA ha).evaluate z X =
      (Matrix.kronecker H (1 : Matrix (Fin N) (Fin N) ℂ) *
        (1 - ∑ r, Matrix.kronecker (A r) (X r)) -
        (z + 1 - a) • Matrix.kronecker firstCoordinateProjection (1 : Matrix (Fin N) (Fin N) ℂ)).submatrix
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  simp_rw [kronecker_mul', Matrix.one_mul]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [metricCoordinatePencil, Pencil.evaluate, Pencil.constant, distinguished,
    firstCoordinateProjection, Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap,
    Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
  split_ifs <;> ring

/-- The minimal self-adjoint pencil attached to the canonical polynomial state
space and a basis of its output kernel. -/
def polynomialMinimalPencil {k : ℕ} (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) : Pencil k (Fintype.card κ) :=
  let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
  metricCoordinatePencil
    (descriptorHankelMatrix (polynomialReciprocalTuple p) b₀ (polynomialReciprocalOutput p) hr B')
    (fun r => LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)) (freeCoefficients p [])
    (descriptorHankelMatrix_hermitian _ _ _ hr hs B')
    (descriptorHankelMatrix_coefficient_hermitian _ _ _ hr hs B')
    (by simpa using (hp.coefficient_reverse []).symm)

/-- Exact realization by the minimal pencil, for all Hermitian matrix sizes. -/
theorem polynomialMinimalPencil_realizes {k : ℕ} (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀ = 0)
    (hb : polynomialReciprocalOutput p b₀ = 1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀) =
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p))) :
    (polynomialMinimalPencil p hp b₀ hb hr hs B).Realizes p := by
  intro N X z hX hz
  let B' := descriptorSchurBasis b₀ (polynomialReciprocalOutput p) hb B
  let H := descriptorHankelMatrix (polynomialReciprocalTuple p) b₀
    (polynomialReciprocalOutput p) hr B'
  let C := Matrix.kronecker (firstCoordinateRow (κ := κ)) (1 : Matrix (Fin N) (Fin N) ℂ)
  let L := Matrix.kronecker H (1 : Matrix (Fin N) (Fin N) ℂ) *
    (1 - ∑ r, Matrix.kronecker (LinearMap.toMatrix B' B' (polynomialReciprocalTuple p r)) (X r)) -
    (z + 1 - freeCoefficients p []) •
      Matrix.kronecker firstCoordinateProjection (1 : Matrix (Fin N) (Fin N) ℂ)
  have hC : C.conjTranspose * C =
      Matrix.kronecker firstCoordinateProjection (1 : Matrix (Fin N) (Fin N) ℂ) := by
    dsimp only [C]
    rw [kronecker_conjTranspose', Matrix.conjTranspose_one, kronecker_mul',
      firstCoordinateRow_square, Matrix.one_mul]
  have hh := polynomialMinimal_metric_resolvent p hp B' b₀ hN hb hr ho hs X hX z hz
  dsimp only at hh
  rw [descriptorSchurBasis_output b₀ _ hb B] at hh
  dsimp only [C] at hC
  rw [hC] at hh
  change L.det ≠ 0 ∧ C * L⁻¹ * C.conjTranspose = _ at hh
  have he : (polynomialMinimalPencil p hp b₀ hb hr hs B).evaluate z X =
      L.submatrix
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _))
        (Equiv.prodCongr (distinguishedIndexEquiv κ).symm (Equiv.refl _)) :=
    metricCoordinatePencil_evaluate _ _ _
      (descriptorHankelMatrix_hermitian _ _ _ hr hs B')
      (descriptorHankelMatrix_coefficient_hermitian _ _ _ hr hs B')
      (by simpa using (hp.coefficient_reverse []).symm) z X
  constructor
  · rw [he, Matrix.det_submatrix_equiv_self]
    exact hh.1
  · intro i j
    rw [he, Matrix.inv_submatrix_equiv]
    change L⁻¹ (Sum.inl (),i) (Sum.inl (),j) = _
    have hc := congrArg (fun M : Matrix (Unit × Fin N) (Unit × Fin N) ℂ => M ((),i) ((),j)) hh.2
    dsimp only [C] at hc
    rw [firstCoordinateRow_compression] at hc
    exact hc

end DistinguishedCoordinates

/-- Every nonconstant self-adjoint polynomial admits a genuine realizing pencil
whose total dimension is the canonical reachable-observable minimum dimension. -/
theorem exists_minimal_selfAdjoint_linearization {k : ℕ} (p : NCPolynomial k)
    (hp : SelfAdjointPolynomial p) (hnc : Nonconstant p) :
    ∃ d : ℕ, ∃ L : Pencil k d, L.Realizes p ∧
      d + 1 = Module.finrank ℂ (PolynomialMinimalState p) := by
  classical
  obtain ⟨b₀, hN, hb, hr, ho, hs⟩ := polynomial_reciprocal_descriptor_symmetric p hp hnc
  let B := Module.finBasis ℂ (LinearMap.ker (polynomialReciprocalOutput p))
  refine ⟨_, polynomialMinimalPencil p hp b₀ hb hr hs B,
    polynomialMinimalPencil_realizes p hp b₀ hN hb hr ho hs B, ?_⟩
  have he := Module.finrank_eq_card_basis (descriptorSchurBasis b₀ _ hb B)
  simpa [Fintype.card_sum, Nat.add_comm] using he.symm

end PolynomialWigner
