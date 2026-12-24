import PolynomialWigner.MinimalPolynomialGrowth
import PolynomialWigner.SchurL2Bounds

/-! Dimension-free bounds for matrices of fixed free polynomials. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option maxHeartbeats 1200000

variable {ι κ n : Type*} [Fintype ι] [Fintype κ] [Fintype n]

theorem norm_sum_sq_le_card_sum (f : κ → ℂ) :
    ‖∑ j, f j‖^2 ≤ (Fintype.card κ : ℝ)*∑ j, ‖f j‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ => (1:ℝ)) (fun j=>‖f j‖)

/-- The dimension cost is only the number of fixed internal blocks. -/
theorem l2ActionBound_matrixComp (A : Matrix ι κ (Matrix n n ℂ)) (C : ι → κ → ℝ)
    (hA : ∀ i j, L2ActionBound (A i j) (C i j)) :
    L2ActionBound (Matrix.comp ι κ n n ℂ A)
      (Real.sqrt ((Fintype.card κ : ℝ)*(∑ i,∑ j, C i j^2))) := by
  intro x
  let E : ℝ := ∑ j:κ,∑ b:n, ‖x (j,b)‖^2
  have hE : ∀ j, (∑ b:n,‖x (j,b)‖^2)≤E := by
    intro j
    exact Finset.single_le_sum (f:=fun j:κ=>∑ b:n,‖x (j,b)‖^2) (fun j _=>Finset.sum_nonneg fun b _=>sq_nonneg _) (Finset.mem_univ j)
  have hcomp (i : ι) (a : n) :
      (Matrix.comp ι κ n n ℂ A).mulVec x (i,a)=∑ j, (A i j).mulVec (fun b=>x (j,b)) a := by
    simp only [Matrix.mulVec,dotProduct,Matrix.comp_apply,Fintype.sum_prod_type]
  have hi (i : ι) :
      (∑ a, ‖(Matrix.comp ι κ n n ℂ A).mulVec x (i,a)‖^2) ≤
        (Fintype.card κ : ℝ)*(∑ j,C i j^2)*E := by
    calc
      _ ≤ ∑ a, (Fintype.card κ : ℝ)*∑ j,‖(A i j).mulVec (fun b=>x (j,b)) a‖^2 := by
        apply Finset.sum_le_sum
        intro a ha
        rw [hcomp]
        exact norm_sum_sq_le_card_sum _
      _ = (Fintype.card κ : ℝ)*∑ j,∑ a,‖(A i j).mulVec (fun b=>x (j,b)) a‖^2 := by
        rw [←Finset.mul_sum,Finset.sum_comm]
      _ ≤ (Fintype.card κ : ℝ)*∑ j,C i j^2*E := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro j hj
        exact (hA i j _).trans (mul_le_mul_of_nonneg_left (hE j) (sq_nonneg _))
      _ = _ := by rw [←Finset.sum_mul,mul_assoc]
  rw [Real.sq_sqrt (by positivity)]
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i,(Fintype.card κ : ℝ)*(∑ j,C i j^2)*E := Finset.sum_le_sum fun i _=>hi i
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul]; rfl

section Reindex
variable {α β : Type*} [Fintype α] [Fintype β]

theorem L2ActionBound.submatrix_equiv {A : Matrix ι κ ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (e : α ≃ ι) (f : β ≃ κ) :
    L2ActionBound (A.submatrix e f) C := by
  intro x
  have he (i : α) : (A.submatrix e f).mulVec x i = A.mulVec (fun j=>x (f.symm j)) (e i) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
    exact Fintype.sum_equiv f _ _ (fun j=>by simp)
  simp only [he]
  rw [show (∑ a, ‖A.mulVec (fun j=>x (f.symm j)) (e a)‖^2) =
    ∑ i, ‖A.mulVec (fun j=>x (f.symm j)) i‖^2 from
      Fintype.sum_equiv e _ _ (fun _=>rfl)]
  exact (hA _).trans_eq (congrArg (fun y:ℝ=>C^2*y)
    (Fintype.sum_equiv f.symm _ _ (fun _=>rfl)))

end Reindex

section Polynomial
open scoped Matrix.L2OpNorm
variable {k N : ℕ} [NeZero N]

/-- Evaluated polynomial blocks have a bound depending on the fixed polynomial
and the operator-norm cutoff, with no physical-size factor. -/
theorem l2ActionBound_evalMatrix (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (hR : 1≤R)
    (hX : ∀ r,‖X r‖≤R) :
    L2ActionBound (evalMatrix p X) (freeCoefficientNormSum p*R^freePolynomialDegree p) := by
  apply (l2ActionBound_opNorm (evalMatrix p X)).mono (by positivity)
  exact norm_evalStarAlgebra_le p X R hR hX

def polynomialBlockL2Constant {k : ℕ} (P : Matrix ι κ (NCPolynomial k)) (R : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card κ : ℝ)*∑ i,∑ j,(freeCoefficientNormSum (P i j)*R^freePolynomialDegree (P i j))^2)

theorem polynomialBlockL2Constant_nonneg {k : ℕ} (P : Matrix ι κ (NCPolynomial k)) (R : ℝ) :
    0≤polynomialBlockL2Constant P R := Real.sqrt_nonneg _

theorem l2ActionBound_evalPolynomialMatrix (P : Matrix ι κ (NCPolynomial k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (hR : 1≤R)
    (hX : ∀ r,‖X r‖≤R) :
    L2ActionBound (evalPolynomialMatrix P X) (polynomialBlockL2Constant P R) := by
  change L2ActionBound (Matrix.comp ι κ (Fin N) (Fin N) ℂ (evalAlgebraMatrix P X)) _
  exact l2ActionBound_matrixComp (evalAlgebraMatrix P X) (fun i j=>freeCoefficientNormSum (P i j)*R^freePolynomialDegree (P i j)) (fun i j=>l2ActionBound_evalMatrix (P i j) X R hR hX)

end Polynomial
end PolynomialWigner
