import PolynomialWigner.SineKernelTransforms
import PolynomialWigner.CauchyDeterminant

/-! Finite determinant decomposition of the universal CMS ratio expression. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open CMS
variable {q : ℕ}

def maskedCauchyMatrix (ε η : Fin q → Bool) (u v : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if ε i ≠ η j then (u i-v j)⁻¹ else 0

theorem signCount_eq_of_opposite_perm (ε η : Fin q → Bool) (σ : Equiv.Perm (Fin q))
    (h : ∀ i, ε i ≠ η (σ i)) : signCount ε false = signCount η true := by
  classical
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    have he : ε i = false := (Finset.mem_filter.mp hi).2
    have hh := h i
    cases hn : η (σ i) <;> simp_all [signCount]
  · intro i hi j hj hij
    exact σ.injective hij
  · intro j hj
    have he : η j = true := (Finset.mem_filter.mp hj).2
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    have hh := h (σ.symm j)
    simp only [σ.apply_symm_apply, he] at hh
    cases hn : ε (σ.symm j) <;> simp_all [signCount]

theorem maskedCauchyMatrix_det_zero_of_unbalanced (ε η : Fin q → Bool)
    (u v : Fin q → ℂ) (h : signCount ε false ≠ signCount η true) :
    Matrix.det (maskedCauchyMatrix ε η u v) = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hn : ¬ ∀ i, ε (σ i) ≠ η i := by
    intro hh
    apply h (signCount_eq_of_opposite_perm ε η σ.symm _)
    intro i
    simpa only [σ.apply_symm_apply] using hh (σ.symm i)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have he : ε (σ i) = η i := not_not.mp hi
  have hz : ∏ j, maskedCauchyMatrix ε η u v (σ j) j = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [maskedCauchyMatrix, he])
  simp only [hz, mul_zero]

theorem signed_exponential_row_split (η : Fin q → Bool) (u v : Fin q → ℂ) (i j : Fin q) :
    Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)/(u i-v j) =
      ∑ b : Bool, Complex.exp (Complex.I*signValue b*u i) *
        ((if b ≠ η j then (u i-v j)⁻¹ else 0) *
          Complex.exp (Complex.I*signValue (η j)*v j)) := by
  have hmul (a b c : ℂ) : Complex.exp a * (c * Complex.exp b) = Complex.exp (a+b)*c := by
    rw [Complex.exp_add]
    ring
  cases h : η j <;>
    simp [Fintype.sum_bool, signValue, div_eq_mul_inv, h, hmul] <;>
    congr 1 <;> congr 1 <;> ring_nf <;> simp

theorem signedCauchyRatio_masked_expansion (η : Fin q → Bool) (u v : Fin q → ℂ) :
    signedCauchyRatio η u v =
      (∑ ε : Fin q → Bool, Complex.exp (phase ε u + phase η v) *
        Matrix.det (maskedCauchyMatrix ε η u v)) /
        Matrix.det (fun i j => (u i-v j)⁻¹) := by
  unfold signedCauchyRatio
  congr 1
  let g : Fin q → Bool → (Fin q → ℂ) := fun i b j =>
    Complex.exp (Complex.I*signValue b*u i) *
      ((if b ≠ η j then (u i-v j)⁻¹ else 0) *
        Complex.exp (Complex.I*signValue (η j)*v j))
  have hrow : (fun i j => Complex.exp (-signValue (η j)*(u i-v j)*Complex.I)/(u i-v j)) =
      (fun i => ∑ b, g i b) := by
    funext i j
    exact signed_exponential_row_split η u v i j
  rw [hrow]
  change Matrix.detRowAlternating.toMultilinearMap (fun i => ∑ b, g i b) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro ε _
  change Matrix.det (Matrix.of fun i j => Complex.exp (Complex.I*signValue (ε i)*u i) *
    (maskedCauchyMatrix ε η u v i j * Complex.exp (Complex.I*signValue (η j)*v j))) = _
  rw [Matrix.det_mul_column]
  have hc : (fun i j => maskedCauchyMatrix ε η u v i j * Complex.exp (Complex.I*signValue (η j)*v j)) =
      Matrix.of (fun i j => Complex.exp (Complex.I*signValue (η j)*v j) * maskedCauchyMatrix ε η u v i j) := by
    ext i j
    exact mul_comm _ _
  rw [hc, Matrix.det_mul_row]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [phase, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end PolynomialWigner
