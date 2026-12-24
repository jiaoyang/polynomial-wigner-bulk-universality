import PolynomialWigner.MaskedCauchyBlocks
import PolynomialWigner.CauchyBlockProducts

/-! Exact quotient of the two Boolean Cauchy blocks by the full Cauchy matrix. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS
variable {q : ℕ}

theorem oppositeSignProduct_eq_blocks (ε : Fin q → Bool) (u w : Fin q → ℂ) :
    (∏ i, ∏ j, if ε i≠ε j then u i-w j else 1) =
      (∏ i : {i // ε i=false}, ∏ j : {i // ε i≠false}, (u i-w j)) *
        (∏ i : {i // ε i≠false}, ∏ j : {i // ε i=false}, (u i-w j)) := by
  classical
  have hf (i : {i // ε i=false}) : ε i=false := i.property
  have ht (i : {i // ε i≠false}) : ε i=true := by
    have hh := i.property
    cases h : ε i <;> simp_all
  rw [prod_prod_partition (fun i => ε i=false)]
  simp only [hf, ht, ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]

theorem sameSignCauchy_ratio_products (ε : Fin q → Bool) (u w : Fin q → ℂ)
    (hu : Function.Injective u) (hw : Function.Injective w) (huw : ∀ i j, u i≠w j) :
    Matrix.det (sameSignCauchyMatrix ε u w) /
      Matrix.det (fun i j => (u i-w j)⁻¹) =
      (∏ i, ∏ j, if ε i≠ε j then u i-w j else 1) /
        ((∏ i : {i // ε i=false}, ∏ j : {i // ε i≠false}, (u i-u j)) *
          (∏ i : {i // ε i=false}, ∏ j : {i // ε i≠false}, (w j-w i))) := by
  rw [sameSignCauchy_det_blocks, oppositeSignProduct_eq_blocks]
  have hd : (fun a b : Fin q => LinearOrder.toDecidableEq a b) =
      (inferInstance : DecidableEq (Fin q)) := Subsingleton.elim _ _
  have h := cauchy_block_ratio (fun i => ε i=false) u w hu hw huw
  rw [hd] at h
  refine h.trans ?_
  congr 1
  simp only [Finset.prod_mul_distrib]

end PolynomialWigner
