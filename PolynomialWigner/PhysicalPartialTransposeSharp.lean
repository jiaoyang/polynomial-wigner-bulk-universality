import PolynomialWigner.PhysicalPartialTransposeL2
import PolynomialWigner.HermitianTraceBound

/-! The literal fixed-internal-dimension partial-transpose bound used in the
proof of (4.35): its Euclidean operator norm is at most d times the original.
Retaining each input block energy avoids an unnecessary square-root loss. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem l2ActionBound_matrixComp_uniform (A : Matrix m m (Matrix n n ℂ)) (C : ℝ)
    (hA : ∀a b,L2ActionBound (A a b) C) :
    L2ActionBound (Matrix.comp m m n n ℂ A) ((Fintype.card m:ℝ)*C) := by
  intro x
  let E : ℝ := ∑b:m,∑j:n,‖x (b,j)‖^2
  have he (a : m) (i : n) :
      (Matrix.comp m m n n ℂ A).mulVec x (a,i)=∑b,(A a b).mulVec (fun j=>x (b,j)) i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.comp_apply,Fintype.sum_prod_type]
  have ha (a : m) :
      (∑i,‖(Matrix.comp m m n n ℂ A).mulVec x (a,i)‖^2)≤
        (Fintype.card m:ℝ)*C^2*E := by
    calc
      _ ≤ ∑i,(Fintype.card m:ℝ)*∑b,‖(A a b).mulVec (fun j=>x (b,j)) i‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [he]
        exact norm_sum_sq_le_card_sum _
      _ = (Fintype.card m:ℝ)*∑b,∑i,‖(A a b).mulVec (fun j=>x (b,j)) i‖^2 := by
        rw [←Finset.mul_sum,Finset.sum_comm]
      _ ≤ (Fintype.card m:ℝ)*∑b,C^2*∑j,‖x (b,j)‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum (fun b _=>hA a b _)
      _ = _ := by rw [←Finset.mul_sum,mul_assoc]
  simp only [Fintype.sum_prod_type]
  calc
    _ ≤ ∑a:m,(Fintype.card m:ℝ)*C^2*E := Finset.sum_le_sum (fun a _=>ha a)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,E]
      ring

/-- Sharp dimension factor, independent of the physical matrix size. -/
theorem L2ActionBound.physicalPartialTranspose_sharp
    {A : Matrix (m×n) (m×n) ℂ} {C : ℝ} (hA : L2ActionBound A C) (hC : 0≤C) :
    L2ActionBound (PolynomialWigner.physicalPartialTranspose A) ((Fintype.card m:ℝ)*C) := by
  exact l2ActionBound_matrixComp_uniform
    (fun a b=>(Matrix.of fun i j=>A (a,i) (b,j)).transpose) C
    (fun a b=>(hA.internalBlock a b).transpose hC)

section OperatorNorm
open scoped Matrix.L2OpNorm

/-- The operator-norm assertion in the article's proof of Lemma 4.6. -/
theorem norm_physicalPartialTranspose_le (A : Matrix (m×n) (m×n) ℂ) :
    ‖physicalPartialTranspose A‖≤(Fintype.card m:ℝ)*‖A‖ :=
  opNorm_le_of_l2ActionBound _ (by positivity)
    ((l2ActionBound_opNorm A).physicalPartialTranspose_sharp (norm_nonneg A))

end OperatorNorm
end PolynomialWigner
