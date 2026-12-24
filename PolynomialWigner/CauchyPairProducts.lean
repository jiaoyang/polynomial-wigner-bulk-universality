import PolynomialWigner.CauchyDeterminant
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort

/-! Pair-product forms of the Cauchy double alternant, with the exact signs
needed by stable Boolean block partitions. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {K : Type*} [Field K]

theorem cauchy_determinant_pair_product {n : ℕ} (u v : Fin n → K)
    (hv : Function.Injective v) (huv : ∀i j,u i≠v j) :
    Matrix.det (fun i j => (u i-v j)⁻¹) =
      (∏i,∏j∈Finset.Ioi i,(u j-u i)*(v i-v j)) / (∏i,∏j,(u i-v j)) := by
  classical
  have hp : (∏i,∏j∈Finset.univ.erase i,(v i-v j)) =
      (∏i,∏j∈Finset.Ioi i,(v j-v i))*(∏i,∏j∈Finset.Ioi i,(v i-v j)) := by
    have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j : Fin n => v j-v i)
    have hd : (fun a b : Fin n => LinearOrder.toDecidableEq a b) =
        (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
    simpa only [Finset.compl_singleton,hd,Finset.prod_mul_distrib,mul_comm] using h.symm
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  rw [cauchy_determinant u v hv huv,hp,← Matrix.det_vandermonde v]
  have hnum : (∏i,∏j∈Finset.Ioi i,(u j-u i)*(v i-v j)) =
      Matrix.det (Matrix.vandermonde u)*(∏i,∏j∈Finset.Ioi i,(v i-v j)) := by
    simp only [Finset.prod_mul_distrib,Matrix.det_vandermonde]
  rw [hnum]
  rw [show Matrix.det (Matrix.vandermonde u) *
      (Matrix.det (Matrix.vandermonde v)*(∏i,∏j∈Finset.Ioi i,(v i-v j))) =
      Matrix.det (Matrix.vandermonde v)*(Matrix.det (Matrix.vandermonde u)*
        (∏i,∏j∈Finset.Ioi i,(v i-v j))) by ring]
  exact mul_div_mul_left _ _ hV

/-- Cauchy's double alternant on any finite linearly ordered index type,
including the sign-filtered subtype blocks used in the ratio expansion. -/
theorem cauchy_determinant_ordered {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u v : ι → K) (hv : Function.Injective v) (huv : ∀i j,u i≠v j) :
    Matrix.det (fun i j => (u i-v j)⁻¹) =
      (∏i,∏j,if i<j then (u j-u i)*(v i-v j) else 1) / (∏i,∏j,(u i-v j)) := by
  classical
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have h := cauchy_determinant_pair_product (fun i => u (e i)) (fun i => v (e i))
    (hv.comp e.injective) (fun i j => huv (e i) (e j))
  have hd := Matrix.det_submatrix_equiv_self e.toEquiv (fun i j => (u i-v j)⁻¹)
  change Matrix.det (fun i j => (u (e i)-v (e j))⁻¹) = _ at hd
  rw [hd] at h
  have hn : (∏i,∏j∈Finset.Ioi i,(u (e j)-u (e i))*(v (e i)-v (e j))) =
      ∏i,∏j,if i<j then (u j-u i)*(v i-v j) else 1 := by
    simp_rw [← Finset.filter_lt_eq_Ioi,Finset.prod_filter]
    apply Fintype.prod_equiv e.toEquiv
    intro i
    apply Fintype.prod_equiv e.toEquiv
    intro j
    change (if i<j then (u (e j)-u (e i))*(v (e i)-v (e j)) else 1) =
      (if e i<e j then (u (e j)-u (e i))*(v (e i)-v (e j)) else 1)
    by_cases hij : i<j
    · rw [if_pos hij,if_pos (e.strictMono hij)]
    · rw [if_neg hij,if_neg (fun h => hij (e.lt_iff_lt.mp h))]
  have hp : (∏i,∏j,(u (e i)-v (e j))) = ∏i,∏j,(u i-v j) := by
    apply Fintype.prod_equiv e.toEquiv
    intro i
    exact Fintype.prod_equiv e.toEquiv _ _ (fun _ => rfl)
  simpa only [hn,hp] using h

theorem cauchy_determinant_ordered_pair_product {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (u v : ι → K)
    (hv : Function.Injective v) (huv : ∀i j,u i≠v j) :
    Matrix.det (fun i j => (u i-v j)⁻¹) =
      (∏i,∏j∈Finset.Ioi i,(u j-u i)*(v i-v j)) / (∏i,∏j,(u i-v j)) := by
  rw [cauchy_determinant_ordered u v hv huv]
  simp_rw [← Finset.filter_lt_eq_Ioi,Finset.prod_filter]

end PolynomialWigner

