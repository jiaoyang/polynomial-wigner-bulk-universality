import PolynomialWigner.SchurOperatorEnergies

/-! Deleting a physical coordinate preserves the original input operator bound. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {N : ℕ}

 theorem L2ActionBound.physicalMinor {A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (i : Fin (N+1)) : L2ActionBound (PolynomialWigner.physicalMinor A i) C := by
  intro x
  let y := Fin.insertNth (α:=fun _=>ℂ) i (0:ℂ) x
  have hyi : y i=0 := by simp [y]
  have hyj (j : Fin N) : y (i.succAbove j)=x j := by simp [y]
  have hmul (j : Fin N) : A.mulVec y (i.succAbove j)=(PolynomialWigner.physicalMinor A i).mulVec x j := by
    simp only [Matrix.mulVec,dotProduct]
    rw [Fin.sum_univ_succAbove _ i]
    simp only [hyi,hyj,mul_zero,zero_add]
    rfl
  have hy : (∑j,‖y j‖^2)=∑j,‖x j‖^2 := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [hyi,hyj,norm_zero,zero_pow (by omega : 2≠0),zero_add]
  have h := hA y
  rw [hy,Fin.sum_univ_succAbove _ i] at h
  simp only [hmul] at h
  linarith [sq_nonneg ‖A.mulVec y i‖]

end PolynomialWigner
