import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-! A Cauchy determinant formula proved by polynomial interpolation. The
coefficient matrix is evaluated at both node families, so all determinant
identities are genuine finite-dimensional algebra. -/
noncomputable section
open scoped BigOperators
open Polynomial
namespace PolynomialWigner

variable {K : Type*} [Field K]

def cauchyInterpolationPolynomial {n : ℕ} (v : Fin n → K) (j : Fin n) : K[X] :=
  ∏ k ∈ Finset.univ.erase j, (X-C (v k))

theorem cauchyInterpolationPolynomial_natDegree {n : ℕ} (v : Fin n → K) (j : Fin n) :
    (cauchyInterpolationPolynomial v j).natDegree < n := by
  unfold cauchyInterpolationPolynomial
  rw [Polynomial.natDegree_prod_of_monic (Finset.univ.erase j)
    (fun k => (X-C (v k) : K[X])) (fun k _ => monic_X_sub_C (v k))]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,Nat.mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
  exact Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (by decide : 0<1)

theorem evaluation_matrix_eq_vandermonde_mul {n : ℕ} (u : Fin n → K)
    (p : Fin n → K[X]) (hp : ∀ j, (p j).natDegree < n) :
    (fun i j => (p j).eval (u i)) =
      Matrix.vandermonde u * (show Matrix (Fin n) (Fin n) K from fun i j => (p j).coeff i) := by
  ext i j
  rw [Matrix.mul_apply,Polynomial.eval_eq_sum_range' (hp j),← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l _
  simp [Matrix.vandermonde_apply,mul_comm]

theorem cauchyInterpolationPolynomial_eval {n : ℕ} (v : Fin n → K) (j : Fin n) (x : K) :
    (cauchyInterpolationPolynomial v j).eval x =
      ∏ k ∈ Finset.univ.erase j, (x-v k) := by
  simp [cauchyInterpolationPolynomial,Polynomial.eval_prod]

theorem cauchyInterpolation_evaluation_self {n : ℕ} (v : Fin n → K) :
    (fun i j => (cauchyInterpolationPolynomial v j).eval (v i)) =
      Matrix.diagonal (fun i => ∏ k ∈ Finset.univ.erase i, (v i-v k)) := by
  ext i j
  rw [cauchyInterpolationPolynomial_eval]
  by_cases hij : i=j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩) (sub_self _)

theorem cauchyInterpolation_evaluation_cross {n : ℕ} (u v : Fin n → K)
    (huv : ∀ i j, u i ≠ v j) :
    (fun i j => (cauchyInterpolationPolynomial v j).eval (u i)) =
      fun i j => (∏ k, (u i-v k))*(u i-v j)⁻¹ := by
  ext i j
  rw [cauchyInterpolationPolynomial_eval]
  have hp := Finset.prod_erase_mul Finset.univ (fun k => u i-v k) (Finset.mem_univ j)
  rw [← hp,mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (huv i j)),mul_one]

/-- The interpolation form of the Cauchy double-alternant identity. -/
theorem cauchy_determinant {n : ℕ} (u v : Fin n → K)
    (hv : Function.Injective v) (huv : ∀ i j, u i ≠ v j) :
    Matrix.det (fun i j => (u i-v j)⁻¹) =
      Matrix.det (Matrix.vandermonde u) *
        (∏ i, ∏ k ∈ Finset.univ.erase i, (v i-v k)) /
        (Matrix.det (Matrix.vandermonde v) * ∏ i, ∏ j, (u i-v j)) := by
  classical
  let A : Matrix (Fin n) (Fin n) K :=
    fun i j => (cauchyInterpolationPolynomial v j).coeff i
  have hnode := congrArg (Matrix.det (R:=K))
    (evaluation_matrix_eq_vandermonde_mul v (cauchyInterpolationPolynomial v)
      (cauchyInterpolationPolynomial_natDegree v))
  rw [cauchyInterpolation_evaluation_self,Matrix.det_diagonal,Matrix.det_mul] at hnode
  have hcross := congrArg (Matrix.det (R:=K))
    (evaluation_matrix_eq_vandermonde_mul u (cauchyInterpolationPolynomial v)
      (cauchyInterpolationPolynomial_natDegree v))
  rw [cauchyInterpolation_evaluation_cross u v huv,Matrix.det_mul] at hcross
  have hscale := Matrix.det_mul_column (fun i => ∏ j, (u i-v j))
    (fun i j => (u i-v j)⁻¹)
  change Matrix.det (fun i j => (∏ l, (u i-v l))*(u i-v j)⁻¹) = _ at hscale
  rw [hscale] at hcross
  have hv0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hp0 : (∏ i, ∏ j, (u i-v j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
      (fun j _ => sub_ne_zero.mpr (huv i j)))
  apply (eq_div_iff (mul_ne_zero hv0 hp0)).mpr
  calc
    _ = Matrix.det (Matrix.vandermonde v) *
        ((∏ i, ∏ j, (u i-v j))*Matrix.det (fun i j => (u i-v j)⁻¹)) := by ring
    _ = _ := by rw [hcross,hnode]; ring

/-- Distinct node families give a genuinely invertible Cauchy matrix. -/
theorem cauchy_determinant_ne_zero {n : ℕ} (u v : Fin n → K)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) :
    Matrix.det (fun i j => (u i-v j)⁻¹) ≠ 0 := by
  rw [cauchy_determinant u v hv huv]
  apply div_ne_zero
  · apply mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hu)
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (hv.ne (Ne.symm (Finset.mem_erase.mp hj).1))
  · apply mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr
      (fun j _ => sub_ne_zero.mpr (huv i j)))

end PolynomialWigner
