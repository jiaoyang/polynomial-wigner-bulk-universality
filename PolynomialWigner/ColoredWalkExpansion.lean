import PolynomialWigner.MatrixWalkExpansion
import Mathlib.Data.List.OfFn

/-! Exact walk expansions for ordered products of differently colored matrices. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- The ordered matrix product with a position-dependent matrix at each step. -/
def matrixWordProduct {n : ℕ} (A : Fin n → Matrix ι ι R) : Matrix ι ι R := (List.ofFn A).prod

/-- Scalar weight of a walk with a matrix assigned to each step. -/
def coloredWalkWeight {n : ℕ} (A : Fin n → Matrix ι ι R) (w : Fin (n+1) → ι) : R :=
  ∏ j, A j (w j.castSucc) (w j.succ)

theorem matrixWordProduct_succ {n : ℕ} (A : Fin (n+1) → Matrix ι ι R) :
    matrixWordProduct A=matrixWordProduct (fun j : Fin n => A j.castSucc)*A (Fin.last n) := by
  unfold matrixWordProduct
  rw [List.ofFn_succ',List.prod_concat]

omit [Fintype ι] [DecidableEq ι] in
theorem coloredWalkWeight_snoc {n : ℕ} (A : Fin (n+1) → Matrix ι ι R)
    (w : Fin (n+1) → ι) (j : ι) :
    coloredWalkWeight A (Fin.snoc w j)=
      coloredWalkWeight (fun t : Fin n => A t.castSucc) w*A (Fin.last n) (w (Fin.last n)) j := by
  rw [coloredWalkWeight,Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change A i.castSucc (w i.castSucc) ((Fin.snoc w j : Fin (n+2) → ι) i.succ.castSucc)=_
  rw [Fin.snoc_castSucc]

/-- Exact entry expansion for an arbitrary ordered matrix word. -/
theorem matrixWordProduct_eq_walk_sum {n : ℕ} (A : Fin n → Matrix ι ι R) (i j : ι) :
    matrixWordProduct A i j=∑ w : Fin (n+1) → ι,
      if w 0=i ∧ w (Fin.last n)=j then coloredWalkWeight A w else 0 := by
  classical
  induction n generalizing i j with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [matrixWordProduct,coloredWalkWeight,Equiv.funUnique,Matrix.one_apply,ite_and]
  | succ n ih =>
    rw [matrixWordProduct_succ,Matrix.mul_apply]
    simp_rw [ih]
    rw [← (Fin.snocEquiv (fun _ : Fin (n+2) => ι)).sum_comp]
    change (∑ k, (∑ w : Fin (n+1) → ι,
      if w 0=i ∧ w (Fin.last n)=k then coloredWalkWeight (fun t : Fin n => A t.castSucc) w else 0)*A (Fin.last n) k j)=
      ∑ q : ι × (Fin (n+1) → ι),
        if (Fin.snoc q.2 q.1 : Fin (n+2) → ι) 0=i ∧
          (Fin.snoc q.2 q.1 : Fin (n+2) → ι) (Fin.last (n+1))=j then
          coloredWalkWeight A (Fin.snoc q.2 q.1) else 0
    have hs (b : ι) (w : Fin (n+1) → ι) : (Fin.snoc w b : Fin (n+2) → ι) 0=w 0 := by
      exact Fin.snoc_castSucc (α := fun _ : Fin (n+2) => ι) b w (0 : Fin (n+1))
    simp only [Fintype.sum_prod_type,coloredWalkWeight_snoc,hs,Fin.snoc_last,Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp only [ite_and,ite_mul,zero_mul]
    by_cases hw : w 0=i <;> simp [hw]

theorem matrixWordProduct_trace_eq_walk_sum {n : ℕ} (A : Fin n → Matrix ι ι R) :
    Matrix.trace (matrixWordProduct A)=∑ w : Fin (n+1) → ι,
      if w 0=w (Fin.last n) then coloredWalkWeight A w else 0 := by
  classical
  simp only [Matrix.trace,Matrix.diag,matrixWordProduct_eq_walk_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w 0=w (Fin.last n)
  · simp [hw]
  · simp [ite_and,hw,show w (Fin.last n)≠w 0 from Ne.symm hw]

end PolynomialWigner
