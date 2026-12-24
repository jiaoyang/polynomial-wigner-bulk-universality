import PolynomialWigner.GeneralRatioDeterminant
import PolynomialWigner.BalancedRationalFactor

/-! Matching the two sign populations turns the masked Cauchy matrix into
two diagonal Cauchy blocks. Permutation signs cancel in determinant ratios. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS
variable {q : ℕ}

def sameSignCauchyMatrix (ε : Fin q → Bool) (u w : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if ε i=ε j then (u i-w j)⁻¹ else 0

theorem maskedCauchy_submatrix_matching (ε η : Fin q → Bool) (u v : Fin q → ℂ)
    (p : Equiv.Perm (Fin q)) (hp : ∀ j, η (p j)=!(ε j)) :
    (maskedCauchyMatrix ε η u v).submatrix id p = sameSignCauchyMatrix ε u (v ∘ p) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, maskedCauchyMatrix, sameSignCauchyMatrix,
    Function.comp_apply, hp]
  cases ε i <;> cases ε j <;> rfl

theorem maskedCauchy_ratio_matching (ε η : Fin q → Bool) (u v : Fin q → ℂ)
    (p : Equiv.Perm (Fin q)) (hp : ∀ j, η (p j)=!(ε j)) :
    Matrix.det (maskedCauchyMatrix ε η u v) / Matrix.det (fun i j => (u i-v j)⁻¹) =
      Matrix.det (sameSignCauchyMatrix ε u (v ∘ p)) /
        Matrix.det (fun i j => (u i-v (p j))⁻¹) := by
  rw [← maskedCauchy_submatrix_matching ε η u v p hp, Matrix.det_permute']
  have hc : (fun i j => (u i-v (p j))⁻¹) =
      (show Matrix (Fin q) (Fin q) ℂ from fun i j => (u i-v j)⁻¹).submatrix id p := rfl
  rw [hc, Matrix.det_permute']
  have hsign : ((p.sign : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero p.sign)
  exact (mul_div_mul_left _ _ hsign).symm

theorem sameSignCauchy_det_blocks (ε : Fin q → Bool) (u w : Fin q → ℂ) :
    Matrix.det (sameSignCauchyMatrix ε u w) =
      Matrix.det (fun i j : {i : Fin q // ε i=false} => (u i-w j)⁻¹) *
        Matrix.det (fun i j : {i : Fin q // ε i≠false} => (u i-w j)⁻¹) := by
  classical
  let s : Set (Fin q) := {i | ε i=false}
  let e := Equiv.Set.sumCompl s
  have hf (i : s) : ε i=false := i.property
  have ht (i : ↥(sᶜ)) : ε i=true := by
    have hh : ε i≠false := i.property
    cases h : ε i <;> simp_all
  have h : (sameSignCauchyMatrix ε u w).submatrix e e = Matrix.fromBlocks
      (fun i j : s => (u i-w j)⁻¹) 0 0
      (fun i j : ↥(sᶜ) => (u i-w j)⁻¹) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (if ε i=ε j then (u i-w j)⁻¹ else 0) = (u i-w j)⁻¹
        simp [hf]
      | inr j =>
        change (if ε i=ε j then (u i-w j)⁻¹ else 0) = 0
        simp [hf, ht]
    | inr i =>
      cases j with
      | inl j =>
        change (if ε i=ε j then (u i-w j)⁻¹ else 0) = 0
        simp [hf, ht]
      | inr j =>
        change (if ε i=ε j then (u i-w j)⁻¹ else 0) = (u i-w j)⁻¹
        simp [ht]
  have hd := congrArg Matrix.det h
  simpa only [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁] using hd

end PolynomialWigner
