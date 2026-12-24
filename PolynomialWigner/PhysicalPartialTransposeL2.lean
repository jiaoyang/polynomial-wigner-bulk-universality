import PolynomialWigner.PhysicalLiftL2

/-! Compression and physical partial transpose preserve Euclidean bounds with
constants depending only on the fixed internal dimension. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Compression to one pair of internal blocks has no physical-size cost. -/
theorem L2ActionBound.internalBlock {A : Matrix (m × n) (m × n) ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (a b : m) :
    L2ActionBound (Matrix.of fun i j=>A (a,i) (b,j)) C := by
  intro x
  let y : m × n → ℂ := fun p=>if p.1=b then x p.2 else 0
  have hm (c : m) (i : n) : A.mulVec y (c,i) = ∑ j,A (c,i) (b,j)*x j := by
    simp only [Matrix.mulVec,dotProduct,y,Fintype.sum_prod_type,mul_ite,mul_zero,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hy : (∑ p,‖y p‖^2) = ∑ j,‖x j‖^2 := by
    simp only [Fintype.sum_prod_type,y,apply_ite,norm_zero,ite_pow,zero_pow (by omega : 2≠0),
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hsub : (∑ i,‖A.mulVec y (a,i)‖^2) ≤ ∑ p,‖A.mulVec y p‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f:=fun c:m=>∑ i,‖A.mulVec y (c,i)‖^2) (fun c _=>Finset.sum_nonneg fun i _=>sq_nonneg _) (Finset.mem_univ a)
  have hs := hsub.trans (hA y)
  rw [hy] at hs
  simp only [hm] at hs
  exact hs

/-- Entrywise conjugation preserves a Euclidean operator bound. -/
theorem L2ActionBound.map_star {A : Matrix m n ℂ} {C : ℝ}
    (hA : L2ActionBound A C) : L2ActionBound (A.map star) C := by
  intro x
  have hm (i : m) : (A.map star).mulVec x i = star (A.mulVec (fun j=>star (x j)) i) := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,star_sum,star_mul,star_star,mul_comm]
  simpa only [hm,norm_star] using hA (fun j=>star (x j))

/-- Ordinary transpose also preserves the Euclidean bound. -/
theorem L2ActionBound.transpose {A : Matrix m n ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (hC : 0≤C) : L2ActionBound A.transpose C := by
  have h := (hA.conjTranspose hC).map_star
  simpa only [Matrix.conjTranspose,Matrix.map_map,Function.comp_def,star_star,Matrix.map_id] using h

/-- Transpose only the physical indices. -/
def physicalPartialTranspose (A : Matrix (m × n) (m × n) ℂ) :
    Matrix (m × n) (m × n) ℂ := Matrix.of fun p q=>A (p.1,q.2) (q.1,p.2)

@[simp] theorem physicalPartialTranspose_apply (A : Matrix (m × n) (m × n) ℂ)
    (a b : m) (i j : n) : physicalPartialTranspose A (a,i) (b,j)=A (a,j) (b,i) := rfl

/-- The constant depends on the internal dimension only. -/
theorem L2ActionBound.physicalPartialTranspose {A : Matrix (m × n) (m × n) ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (hC : 0≤C) :
    L2ActionBound (PolynomialWigner.physicalPartialTranspose A)
      (Real.sqrt ((Fintype.card m : ℝ)^3*C^2)) := by
  have h := l2ActionBound_matrixComp
    (fun a b=> (Matrix.of fun i j=>A (a,i) (b,j)).transpose)
    (fun _ _=>C) (fun a b=>(hA.internalBlock a b).transpose hC)
  convert h using 1
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  ring

end PolynomialWigner
