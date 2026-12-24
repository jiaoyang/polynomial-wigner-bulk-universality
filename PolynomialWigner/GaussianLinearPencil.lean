import PolynomialWigner.GaussianBulkReference
import PolynomialWigner.SchurPolynomialGrowth
import PolynomialWigner.ActualSingleProductJets

/-! The scalar pencil of p=X, with its exact ordinary matrix resolvent. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

/-- The one-dimensional linearization is H-z itself. -/
def gaussianLinearPencil : Pencil 1 0 where
  K₀ := 0
  K _ := -1
  hermitian₀ := by simp
  hermitian _ := by simp

def linearMatrixIndex (N : ℕ) : Fin N ≃ Fin 1 × Fin N where
  toFun i := (0,i)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := by ext <;> simp [Subsingleton.elim p.1 0]

@[simp] theorem linearMatrixIndex_symm (N : ℕ) (p : Fin 1 × Fin N) :
    (linearMatrixIndex N).symm p=p.2 := rfl

theorem gaussianLinearPencil_evaluate {N : ℕ}
    (X : Fin 1 → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    gaussianLinearPencil.evaluate z X=Matrix.reindex (linearMatrixIndex N) (linearMatrixIndex N)
      (X 0-z • 1) := by
  ext a b
  have ha : a.1=0 := by exact Subsingleton.elim (α:=Fin 1) _ _
  have hb : b.1=0 := by exact Subsingleton.elim (α:=Fin 1) _ _
  simp [Pencil.evaluate,Pencil.constant,gaussianLinearPencil,distinguished,ha,hb,
    Matrix.reindex_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  split_ifs <;> ring

theorem gaussianLinearPencil_inverse {N : ℕ}
    (X : Fin 1 → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (gaussianLinearPencil.evaluate z X)⁻¹=Matrix.reindex (linearMatrixIndex N) (linearMatrixIndex N)
      (X 0-z • 1)⁻¹ := by
  rw [gaussianLinearPencil_evaluate,Matrix.inv_reindex]

theorem gaussianLinearPencil_realizes : gaussianLinearPencil.Realizes gaussianLinearPolynomial := by
  intro N X z hX hz
  constructor
  · rw [gaussianLinearPencil_evaluate,Matrix.det_reindex_self]
    exact hermitian_shift_det_ne_zero (X 0) (hX 0) z hz
  · intro i j
    rw [gaussianLinearPencil_inverse]
    simp [gaussianLinearPolynomial,evalMatrix,Matrix.reindex_apply,linearMatrixIndex]

theorem gaussianLinearPencil_physicalResolvent {N : ℕ}
    (X : Fin 1 → Matrix (Fin N) (Fin N) ℂ) (z : ℂ)
    (i j : Fin N) (a b : Fin 1) :
    gaussianLinearPencil.physicalResolvent z X i j a b=(X 0-z • 1)⁻¹ i j := by
  simp [Pencil.physicalResolvent,gaussianLinearPencil_inverse,physicalBlocks_apply,Matrix.reindex_apply]

/-- Uniform in all real entry values, so scalar Gaussian integration by parts
applies without any exceptional event or truncation. -/
theorem gaussianLinearPencil_entry_bound {N : ℕ}
    (X : Fin 1 → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).IsHermitian)
    (z : ℂ) (hz : z.im≠0) (a b : Fin 1 × Fin N) :
    ‖(gaussianLinearPencil.evaluate z X)⁻¹ a b‖≤(N:ℝ)*|z.im|⁻¹ := by
  rw [gaussianLinearPencil_inverse]
  simpa only [Matrix.reindex_apply,linearMatrixIndex_symm,Fintype.card_fin] using hermitian_resolvent_entry_bound (X 0) (hX 0) z hz a.2 b.2

end PolynomialWigner
