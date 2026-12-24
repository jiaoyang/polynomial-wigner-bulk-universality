import PolynomialWigner.OverlapCoefficientEnergy

/-! Actual lifted-column overlap row and column sums, directly from the
Euclidean operator bound of the Schur lift. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

 theorem L2ActionBound.internalRows {A : Matrix (m×n) l ℂ} {C : ℝ}
    (hA : L2ActionBound A C) (a : m) :
    L2ActionBound (Matrix.of fun i j=>A (a,i) j) C := by
  intro x
  have hsub : (∑i:n,‖A.mulVec x (a,i)‖^2)≤∑p:m×n,‖A.mulVec x p‖^2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f:=fun c:m=>∑i:n,‖A.mulVec x (c,i)‖^2)
      (fun c _=>Finset.sum_nonneg fun i _=>sq_nonneg _) (Finset.mem_univ a)
  exact hsub.trans (hA x)

variable [DecidableEq m] {N : ℕ}

 theorem physicalOverlap_row_energy_bound (V : Matrix (m×Fin N) (Fin N) ℂ)
    (v : ℝ) (hv : 0≤v) (hV : L2ActionBound V v) (i : Fin N) :
    (∑j,overlapHSSq (physicalOverlap V i j))≤(Fintype.card m : ℝ)*v^4 := by
  have hb (a b : m) : (∑j,‖physicalOverlap V i j a b‖^2)≤v^2*∑p,‖V (a,p) i‖^2 := by
    have h := ((hV.internalRows b).conjTranspose hv) (fun p=>V (a,p) i)
    simpa only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Matrix.of_apply,
      physicalOverlap_apply,mul_comm] using h
  have hc := column_energy_le_action V v hV i
  rw [Fintype.sum_prod_type] at hc
  calc
    _ = ∑a:m,∑b:m,∑j:Fin N,‖physicalOverlap V i j a b‖^2 := by
      unfold overlapHSSq
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ ≤ ∑a:m,∑b:m,v^2*∑p,‖V (a,p) i‖^2 := by
      exact Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=>hb a b
    _ = (Fintype.card m : ℝ)*v^2*(∑a:m,∑p,‖V (a,p) i‖^2) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,mul_assoc]
    _ ≤ (Fintype.card m : ℝ)*v^2*v^2 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

 theorem physicalOverlap_column_energy_bound (V : Matrix (m×Fin N) (Fin N) ℂ)
    (v : ℝ) (hv : 0≤v) (hV : L2ActionBound V v) (j : Fin N) :
    (∑i,overlapHSSq (physicalOverlap V i j))≤(Fintype.card m : ℝ)*v^4 := by
  have he (i : Fin N) : overlapHSSq (physicalOverlap V i j)=overlapHSSq (physicalOverlap V j i) := by
    rw [←physicalOverlap_conjTranspose V j i,overlapHSSq_conjTranspose]
  simp only [he]
  exact physicalOverlap_row_energy_bound V v hv hV j

end PolynomialWigner
