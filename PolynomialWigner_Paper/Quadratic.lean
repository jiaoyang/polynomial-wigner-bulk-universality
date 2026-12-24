import PolynomialWigner.Algebra

noncomputable section
namespace PolynomialWigner.Paper45
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- F_E as a matrix. K denotes K₀ - EJ. -/
def defect (K : Matrix ι ι ℂ) (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 - K * X + S X * X

/-- First assertion of Lemma 6.7, before taking a trace. -/
theorem matrix_quadratic (K A Q : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hp : (K - S (A + Complex.I • Q)) * (A + Complex.I • Q) = 1)
    (hm : (K - S (A + (-Complex.I) • Q)) * (A + (-Complex.I) • Q) = 1)
    (s : ℂ) : defect K S (A + s • Q) = (s^2 + 1) • (S Q * Q) := by
  let B := S A * Q + S Q * A - K * Q
  have expansion (t : ℂ) :
      defect K S (A + t • Q) = (t^2) • (S Q * Q) + t • B + defect K S A := by
    simp only [B, defect, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_smul, pow_two, smul_sub, smul_add]
    abel
  have root (t : ℂ) (ht : (K - S (A + t • Q)) * (A + t • Q) = 1) :
      defect K S (A + t • Q) = 0 := by
    rw [sub_mul] at ht
    unfold defect
    rw [← ht]
    abel
  have hp' := root _ hp
  have hm' := root _ hm
  rw [expansion] at hp' hm' ⊢
  ext i j
  have h₁ := congrArg (fun T => T i j) hp'
  have h₂ := congrArg (fun T => T i j) hm'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h₁ h₂ ⊢
  rw [mul_comm (Complex.I^2), mul_comm Complex.I] at h₁
  rw [mul_comm ((-Complex.I)^2), mul_comm (-Complex.I)] at h₂
  rw [mul_comm (s^2), mul_comm s, mul_comm (s^2 + 1)]
  exact quadratic_roots_I_negI _ _ _ h₁ h₂ s

#print axioms matrix_quadratic
end PolynomialWigner.Paper45
