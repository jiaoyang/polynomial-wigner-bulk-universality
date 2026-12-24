import PolynomialWigner.WalkSupport
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact finite path expansion of matrix powers and traces. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

def matrixWalkWeight (A : Matrix ι ι R) {n : ℕ} (w : Fin (n+1) → ι) : R :=
  ∏ j : Fin n, A (w j.castSucc) (w j.succ)

omit [Fintype ι] [DecidableEq ι] in
theorem matrixWalkWeight_snoc (A : Matrix ι ι R) {n : ℕ} (w : Fin (n+1) → ι) (j : ι) :
    matrixWalkWeight A (Fin.snoc w j)=matrixWalkWeight A w*A (w (Fin.last n)) j := by
  rw [matrixWalkWeight,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change A (w i.castSucc) ((Fin.snoc w j : Fin (n+2) → ι) i.succ.castSucc)=_
  rw [Fin.snoc_castSucc]

theorem matrix_pow_eq_walk_sum (A : Matrix ι ι R) (n : ℕ) (i j : ι) :
    (A^n) i j=∑w : Fin (n+1) → ι,
      if w 0=i ∧ w (Fin.last n)=j then matrixWalkWeight A w else 0 := by
  classical
  induction n generalizing i j with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [matrixWalkWeight,Equiv.funUnique,Matrix.one_apply,ite_and]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.snocEquiv (fun _ : Fin (n+2) => ι)).sum_comp]
    change (∑ k, (∑ w : Fin (n+1) → ι,
      if w 0=i ∧ w (Fin.last n)=k then matrixWalkWeight A w else 0)*A k j)=
      ∑ p : ι × (Fin (n+1) → ι),
        if (Fin.snoc p.2 p.1 : Fin (n+2) → ι) 0=i ∧
          (Fin.snoc p.2 p.1 : Fin (n+2) → ι) (Fin.last (n+1))=j then
          matrixWalkWeight A (Fin.snoc p.2 p.1) else 0
    have hs (b : ι) (w : Fin (n+1) → ι) : (Fin.snoc w b : Fin (n+2) → ι) 0=w 0 := by
      exact Fin.snoc_castSucc (α := fun _ : Fin (n+2) => ι) b w (0 : Fin (n+1))
    simp only [Fintype.sum_prod_type,matrixWalkWeight_snoc,hs,Fin.snoc_last,Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp only [ite_and,ite_mul,zero_mul]
    by_cases hw : w 0=i <;> simp [hw]

/-- The trace is the sum of precisely the closed walk weights. -/
theorem matrix_trace_pow_eq_walk_sum (A : Matrix ι ι R) (n : ℕ) :
    Matrix.trace (A^n)=∑w : Fin (n+1) → ι,
      if w 0=w (Fin.last n) then matrixWalkWeight A w else 0 := by
  classical
  simp only [Matrix.trace,Matrix.diag,matrix_pow_eq_walk_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w 0=w (Fin.last n)
  · simp [hw]
  · simp [ite_and,hw,show w (Fin.last n)≠w 0 from Ne.symm hw]

end PolynomialWigner
