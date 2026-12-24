import PolynomialWigner.MinimalAuxiliary

/-! The auxiliary metric in the minimal Schur decomposition is Hermitian and
invertible, and its affine coefficients are Hermitian. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- Restricting the normalized descriptor form to the output kernel leaves a
nondegenerate form because the discarded input direction has norm one. -/
theorem descriptorHankelForm_kernel_nondegenerate
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (ho : Observable A c) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (y : LinearMap.ker c)
    (hy : ∀ x : LinearMap.ker c, descriptorHankelForm A b c hr x y = 0) : y = 0 := by
  apply Subtype.ext
  apply descriptorHankelForm_nondegenerate A b c hr ho hs
  intro x
  have he : x = c x • b + descriptorKernelProjection b c x := by simp
  rw [he, descriptorHankelForm_add_left A b c hr hs,
    descriptorHankelForm_smul_left A b c hr hs, descriptorHankelForm_input A b c hr hs]
  have hyc : c y = 0 := y.property
  rw [hyc, mul_zero, zero_add]
  exact hy ⟨_, descriptorKernelProjection_mem b c hb x⟩

theorem descriptorHankelForm_kernel_basis_right {κ : Type*} [Fintype κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (B : Basis κ ℂ (LinearMap.ker c)) (x y : LinearMap.ker c) :
    descriptorHankelForm A b c hr x y =
      ∑ j, B.repr y j * descriptorHankelForm A b c hr x (B j) := by
  conv_lhs => rw [← B.sum_repr y]
  simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [descriptorHankelForm_sum_right]
  simp only [descriptorHankelForm_smul_right]

theorem descriptorHankelForm_kernel_basis_left {κ : Type*} [Fintype κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) (x y : LinearMap.ker c) :
    descriptorHankelForm A b c hr x y =
      ∑ j, star (B.repr x j) * descriptorHankelForm A b c hr (B j) y := by
  conv_lhs => rw [← B.sum_repr x]
  simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [descriptorHankelForm_sum_left A b c hr hs]
  simp only [descriptorHankelForm_smul_left A b c hr hs]

def descriptorAuxiliaryMetric {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (B : Basis κ ℂ (LinearMap.ker c)) : Matrix κ κ ℂ :=
  fun i j => descriptorHankelForm A b c hr (B i) (B j)

theorem descriptorAuxiliaryMetric_hermitian {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) :
    (descriptorAuxiliaryMetric A b c hr B).conjTranspose = descriptorAuxiliaryMetric A b c hr B := by
  ext i j
  exact (descriptorHankelForm_hermitian A b c hr hs (B i) (B j)).symm

theorem descriptorAuxiliaryMetric_det_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (ho : Observable A c) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) : (descriptorAuxiliaryMetric A b c hr B).det ≠ 0 := by
  intro hz
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let y : LinearMap.ker c := B.equivFun.symm v
  have hyrepr (j : κ) : B.repr y j = v j := by
    change B.equivFun (B.equivFun.symm v) j = v j
    rw [LinearEquiv.apply_symm_apply]
  have hy (i : κ) : descriptorHankelForm A b c hr (B i) y = 0 := by
    rw [descriptorHankelForm_kernel_basis_right A b c hr B]
    have he := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, descriptorAuxiliaryMetric, Pi.zero_apply] at he
    simpa only [hyrepr, mul_comm] using he
  have hyzero : y = 0 := by
    apply descriptorHankelForm_kernel_nondegenerate A b c hr ho hb hs
    intro x
    rw [descriptorHankelForm_kernel_basis_left A b c hr hs B]
    simp [hy]
  apply hv
  funext i
  rw [← hyrepr, hyzero, map_zero]
  rfl

/-- Orthogonal compression preserves self-adjointness for the descriptor form. -/
theorem descriptorHankelForm_auxiliary_intertwines
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (r : ι) (x y : LinearMap.ker c) :
    descriptorHankelForm A b c hr (descriptorAuxiliaryTuple A b c hb r x) y =
      descriptorHankelForm A b c hr x (descriptorAuxiliaryTuple A b c hb r y) := by
  have hx : c x = 0 := x.property
  have hy : c y = 0 := y.property
  have hxb : descriptorHankelForm A b c hr x b = 0 := by
    rw [descriptorHankelForm_hermitian A b c hr hs, descriptorHankelForm_input A b c hr hs, hx]
    simp
  simp only [descriptorAuxiliaryTuple_apply, descriptorKernelProjection_apply,
    sub_eq_add_neg, descriptorHankelForm_add_left A b c hr hs,
    descriptorHankelForm_add_right]
  rw [show -(c (A r x) • b) = (-c (A r x)) • b by simp,
    show -(c (A r y) • b) = (-c (A r y)) • b by simp,
    descriptorHankelForm_smul_left A b c hr hs, descriptorHankelForm_smul_right,
    descriptorHankelForm_input A b c hr hs, hy, hxb]
  simp only [mul_zero, add_zero]
  exact descriptorHankelForm_intertwines A b c hr hs r x y

/-- The actual auxiliary pencil has Hermitian coefficient matrices. -/
theorem descriptorAuxiliaryMetric_coefficient_hermitian {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) (r : ι) :
    (descriptorAuxiliaryMetric A b c hr B *
      LinearMap.toMatrix B B (descriptorAuxiliaryTuple A b c hb r)).conjTranspose =
    descriptorAuxiliaryMetric A b c hr B *
      LinearMap.toMatrix B B (descriptorAuxiliaryTuple A b c hb r) := by
  rw [Matrix.conjTranspose_mul, descriptorAuxiliaryMetric_hermitian A b c hr hs]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    descriptorAuxiliaryMetric]
  rw [← descriptorHankelForm_kernel_basis_left A b c hr hs B,
    descriptorHankelForm_auxiliary_intertwines A b c hr hb hs,
    descriptorHankelForm_kernel_basis_right A b c hr B]
  apply Finset.sum_congr rfl
  intro a _
  ring

end PolynomialWigner
