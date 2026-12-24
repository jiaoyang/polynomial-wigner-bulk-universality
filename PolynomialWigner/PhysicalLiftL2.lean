import PolynomialWigner.MinimalSchurL2
import PolynomialWigner.CoefficientCutScales

/-! Constant internal matrices act on physical coordinates with no N loss. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def fullPhysicalLift (B : Matrix m m ℂ) : Matrix (m × n) (m × n) ℂ :=
  physicalBlocks.symm (physicalLift B)

@[simp] theorem fullPhysicalLift_apply (B : Matrix m m ℂ) (a b : m) (i j : n) :
    fullPhysicalLift B (a,i) (b,j) = if i=j then B a b else 0 := by
  have h := congrArg (fun A=>A i j a b) (physicalBlocks.apply_symm_apply (physicalLift (n:=n) B))
  by_cases hij : i=j
  · simpa [fullPhysicalLift,physicalLift,Matrix.diagonal_apply,hij] using h
  · simpa [fullPhysicalLift,physicalLift,Matrix.diagonal_apply,hij] using h

@[simp] theorem fullPhysicalLift_conjTranspose (B : Matrix m m ℂ) :
    (fullPhysicalLift (n:=n) B).conjTranspose=fullPhysicalLift B.conjTranspose := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp only [Matrix.conjTranspose_apply,fullPhysicalLift_apply]
  by_cases h:i=j
  · simp only [h,if_true,star_zero]
  · simp only [h,Ne.symm h,if_false,star_zero]

theorem l2ActionBound_fullPhysicalLift (B : Matrix m m ℂ) (b : ℝ)
    (hB : L2ActionBound B b) : L2ActionBound (fullPhysicalLift (n:=n) B) b := by
  intro x
  have he (a : m) (i : n) : (fullPhysicalLift B).mulVec x (a,i)=B.mulVec (fun c=>x (c,i)) a := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,fullPhysicalLift_apply,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [Fintype.sum_prod_type,he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i:n,b^2*∑ a:m,‖x (a,i)‖^2 := Finset.sum_le_sum fun i _=>hB (fun a=>x (a,i))
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_comm]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- An entry bound transfers to the internal block norm with fixed cost. -/
theorem physical_block_norm_le (A : Matrix (m × n) (m × n) ℂ) (R : ℝ)
    (hR : 0≤R) (hA : ∀ a b,‖A a b‖≤R) (i j : n) :
    ‖physicalBlocks A i j‖≤(Fintype.card m : ℝ)*R := by
  apply matrix_opNorm_le_row_sum _ _ (by positivity)
  intro a
  have h := Finset.sum_le_sum (fun b (_ : b∈Finset.univ)=>hA (a,i) (b,j))
  simpa only [physicalBlocks_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

end PolynomialWigner
