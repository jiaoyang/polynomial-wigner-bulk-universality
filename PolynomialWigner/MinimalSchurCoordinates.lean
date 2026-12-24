import PolynomialWigner.MinimalAuxiliaryMetric
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Coordinates with the reciprocal input as the distinguished first direction. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]

/-- Split a state into its scalar output and its component in the output kernel. -/
def descriptorStateSplit (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1) :
    V ≃ₗ[ℂ] ℂ × LinearMap.ker c where
  toFun x := (c x, ⟨descriptorKernelProjection b c x, descriptorKernelProjection_mem b c hb x⟩)
  invFun x := x.1 • b + x.2
  left_inv x := by simp
  right_inv x := by
    rcases x with ⟨a, y⟩
    have hy : c y = 0 := y.property
    apply Prod.ext
    · simp [hb, hy]
    · apply Subtype.ext
      simp [descriptorKernelProjection_apply, hb, hy]
  map_add' x y := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp only [Prod.mk_add_mk, Prod.snd_add, Submodule.coe_add]
      exact (descriptorKernelProjection b c).map_add x y
  map_smul' a x := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      exact (descriptorKernelProjection b c).map_smul a x

@[simp] theorem descriptorStateSplit_symm_apply (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1)
    (a : ℂ) (y : LinearMap.ker c) : (descriptorStateSplit b c hb).symm (a, y) = a • b + y := rfl

/-- A basis with the normalized input in its first coordinate. -/
def descriptorSchurBasis {κ : Type*} (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1)
    (B : Basis κ ℂ (LinearMap.ker c)) : Basis (Unit ⊕ κ) ℂ V :=
  ((Basis.singleton Unit ℂ).prod B).map (descriptorStateSplit b c hb).symm

@[simp] theorem descriptorSchurBasis_inl {κ : Type*} (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1)
    (B : Basis κ ℂ (LinearMap.ker c)) (u : Unit) : descriptorSchurBasis b c hb B (Sum.inl u) = b := by
  simp [descriptorSchurBasis, Basis.prod_apply, LinearMap.inl_apply]

@[simp] theorem descriptorSchurBasis_inr {κ : Type*} (b : V) (c : V →ₗ[ℂ] ℂ) (hb : c b = 1)
    (B : Basis κ ℂ (LinearMap.ker c)) (i : κ) : descriptorSchurBasis b c hb B (Sum.inr i) = B i := by
  simp [descriptorSchurBasis, Basis.prod_apply, LinearMap.inr_apply]

/-- The constant Hermitian metric has a scalar one and the invertible auxiliary
metric as its two diagonal blocks. -/
theorem descriptorSchurBasis_metric {κ : Type*}
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) :
    descriptorHankelMatrix A b c hr (descriptorSchurBasis b c hb B) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (descriptorAuxiliaryMetric A b c hr B) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [descriptorHankelMatrix, descriptorHankelForm_input A b c hr hs, hb]
    | inr j =>
      have hj : c (B j) = 0 := (B j).property
      simp [descriptorHankelMatrix, descriptorHankelForm_input A b c hr hs, hj]
  | inr i =>
    cases j with
    | inl j =>
      have hi : c (B i) = 0 := (B i).property
      simp [descriptorHankelMatrix, descriptorHankelForm_hermitian A b c hr hs (B i) b,
        descriptorHankelForm_input A b c hr hs, hi]
    | inr j => simp [descriptorHankelMatrix, descriptorAuxiliaryMetric]

/-- Multiplying the Gram matrix by the state operator evaluates the form on
that operator. -/
theorem descriptorHankelMatrix_mul_toMatrix_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ) (hr : DescriptorReachable A b)
    (B : Basis κ ℂ V) (T : Module.End ℂ V) (i j : κ) :
    (descriptorHankelMatrix A b c hr B * LinearMap.toMatrix B B T) i j =
      descriptorHankelForm A b c hr (B i) (T (B j)) := by
  rw [descriptorHankelForm_basis_right A b c hr B]
  simp only [Matrix.mul_apply, descriptorHankelMatrix, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The lower coefficient block of the distinguished-coordinate pencil is the
metric times the compressed auxiliary state operator. -/
theorem descriptorSchurBasis_auxiliary_coefficient {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : ι → Module.End ℂ V) (b : V) (c : V →ₗ[ℂ] ℂ)
    (hr : DescriptorReachable A b) (hb : c b = 1)
    (hs : ∀ w, c (wordProduct A w b) = star (c (wordProduct A w.reverse b)))
    (B : Basis κ ℂ (LinearMap.ker c)) (r : ι) (i j : κ) :
    (descriptorHankelMatrix A b c hr (descriptorSchurBasis b c hb B) *
      LinearMap.toMatrix (descriptorSchurBasis b c hb B) (descriptorSchurBasis b c hb B) (A r))
      (Sum.inr i) (Sum.inr j) =
    (descriptorAuxiliaryMetric A b c hr B *
      LinearMap.toMatrix B B (descriptorAuxiliaryTuple A b c hb r)) i j := by
  rw [descriptorHankelMatrix_mul_toMatrix_apply]
  simp only [descriptorSchurBasis_inr]
  have hxb : descriptorHankelForm A b c hr (B i) b = 0 := by
    rw [descriptorHankelForm_hermitian A b c hr hs, descriptorHankelForm_input A b c hr hs]
    have hi : c (B i) = 0 := (B i).property
    simp [hi]
  have he : descriptorHankelForm A b c hr (B i) (A r (B j)) =
      descriptorHankelForm A b c hr (B i) (descriptorAuxiliaryTuple A b c hb r (B j)) := by
    simp only [descriptorAuxiliaryTuple_apply, descriptorKernelProjection_apply, sub_eq_add_neg,
      descriptorHankelForm_add_right]
    rw [show -(c (A r (B j)) • b) = (-c (A r (B j))) • b by simp,
      descriptorHankelForm_smul_right, hxb]
    simp
  rw [he, descriptorHankelForm_kernel_basis_right A b c hr B]
  simp only [Matrix.mul_apply, descriptorAuxiliaryMetric, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- A polynomial, physically normalized column for the feedback pencil. This
identity does not require the scalar Schur complement to be invertible. -/
theorem feedback_polynomial_column {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (N G : Matrix m m ℂ) (B b₀ : Matrix m n ℂ) (c : Matrix n m ℂ)
    (hcb : c * b₀ = 1) (hNb : N * b₀ = 0) (hG : (1 - N) * G = 1) :
    let f : Matrix n n ℂ := 1 - c * G * B
    let U : Matrix m n ℂ := b₀ * f + G * B
    c * U = 1 ∧ (1 - (N + B * c)) * U = b₀ * f := by
  intro f U
  have hnorm : c * U = 1 := by
    dsimp [U]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hcb, Matrix.one_mul]
    dsimp [f]
    simp only [Matrix.mul_assoc, sub_add_cancel]
  refine ⟨hnorm, ?_⟩
  have hb : (1 - N) * b₀ = b₀ := by rw [Matrix.sub_mul, Matrix.one_mul, hNb, sub_zero]
  have he : 1 - (N + B * c) = (1 - N) - B * c := by abel
  rw [he, Matrix.sub_mul, Matrix.mul_assoc, hnorm, Matrix.mul_one]
  dsimp [U]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, hb, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  abel

/-- A normalized polynomial column determines the Schur complement whenever
an auxiliary inverse is available. -/
theorem schur_eq_of_polynomial_column {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (a f : Matrix m m ℂ) (b : Matrix n m ℂ) (D Q : Matrix n n ℂ)
    (U : Matrix (m ⊕ n) m ℂ) (hU : U.toRows₁ = 1)
    (hL : Matrix.fromBlocks a b.conjTranspose b D * U = Matrix.fromRows f 0)
    (hQ : Q * D = 1) : a - b.conjTranspose * Q * b = f := by
  have hu : U = Matrix.fromRows 1 U.toRows₂ := by
    rw [← hU, Matrix.fromRows_toRows]
  rw [hu, Matrix.fromBlocks_mul_fromRows] at hL
  have ht := congrArg Matrix.toRows₁ hL
  have hb := congrArg Matrix.toRows₂ hL
  simp only [Matrix.toRows₁_fromRows, Matrix.mul_one] at ht
  simp only [Matrix.toRows₂_fromRows, Matrix.mul_one] at hb
  have hv : U.toRows₂ = -(Q * b) := by
    have he := congrArg (fun M => Q * M) hb
    change Q * (b + D * U.toRows₂) = Q * 0 at he
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  rw [hv, Matrix.mul_neg, ← Matrix.mul_assoc] at ht
  exact ht

end PolynomialWigner
