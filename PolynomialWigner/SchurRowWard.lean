import PolynomialWigner.SchurCentralEnergy
import PolynomialWigner.HigherCumulants

/-! The actual Schur row and column Ward estimates in (3.19). -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

def rowEnergy (A : Matrix m n ℂ) (i : m) : ℝ := ∑ j, ‖A i j‖^2

theorem rowEnergy_nonneg (A : Matrix m n ℂ) (i : m) : 0 ≤ rowEnergy A i :=
  Finset.sum_nonneg (fun j _ => sq_nonneg _)

theorem rowEnergy_eq_gram (A : Matrix m n ℂ) (i : m) :
    rowEnergy A i = ((A*A.conjTranspose) i i).re := by
  simp only [rowEnergy,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

theorem rowEnergy_add_le (A B : Matrix m n ℂ) (i : m) :
    rowEnergy (A+B) i ≤ 2*(rowEnergy A i+rowEnergy B i) := by
  simp only [rowEnergy,Matrix.add_apply,mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖A i j‖-‖B i j‖)]

/-- Right multiplication costs only the Euclidean operator bound of its adjoint. -/
theorem rowEnergy_mul_right_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) (C : ℝ)
    (hB : L2ActionBound B.conjTranspose C) (i : l) :
    rowEnergy (A*B) i ≤ C^2*rowEnergy A i := by
  have h := hB (fun j => star (A i j))
  have he (j : n) : B.conjTranspose.mulVec (fun j => star (A i j)) j = star ((A*B) i j) := by
    simp only [Matrix.mulVec,Matrix.mul_apply,dotProduct,Matrix.conjTranspose_apply,star_sum,star_mul]
  simpa only [he,norm_star,rowEnergy] using h

/-- The column test by a coordinate vector gives the corresponding row
bound for an adjoint, without introducing a dimension factor. -/
theorem rowEnergy_le_action {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℂ) (C : ℝ) (hA : L2ActionBound A.conjTranspose C) (i : m) :
    rowEnergy A i ≤ C^2 := by
  have h := hA (Pi.single i 1)
  simpa [Matrix.mulVec_single_one,Matrix.conjTranspose_apply,rowEnergy,Pi.single_apply,apply_ite] using h

/-- Multiplication of a row and a column is controlled by their true square sums. -/
theorem norm_mul_entry_le_row_column (A : Matrix l m ℂ) (B : Matrix m n ℂ) (i : l) (j : n) :
    ‖(A*B) i j‖ ≤ Real.sqrt (rowEnergy A i)*Real.sqrt (rowEnergy B.conjTranspose j) := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun r => ‖A i r‖) (fun r => ‖B r j‖)
  simpa only [rowEnergy,Matrix.conjTranspose_apply,norm_star] using h

/-- Bounded internal observables can be inserted between such a row and column. -/
theorem norm_sandwich_entry_le (A B C : Matrix n n ℂ) (b R S : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hS : 0 ≤ S) (hB : L2ActionBound B.conjTranspose b)
    (hA : ∀ i, rowEnergy A i ≤ R^2) (hC : ∀ j, rowEnergy C.conjTranspose j ≤ S^2)
    (i j : n) : ‖(A*B*C) i j‖ ≤ R*b*S := by
  apply (norm_mul_entry_le_row_column (A*B) C i j).trans
  have hr : Real.sqrt (rowEnergy (A*B) i) ≤ b*R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hb hR,?_⟩
    simpa only [mul_pow] using (rowEnergy_mul_right_le A B b hB i).trans
      (mul_le_mul_of_nonneg_left (hA i) (sq_nonneg b))
  have hc : Real.sqrt (rowEnergy C.conjTranspose j) ≤ S := Real.sqrt_le_iff.mpr ⟨hS,hC j⟩
  exact (mul_le_mul hr hc (Real.sqrt_nonneg _) (mul_nonneg hb hR)).trans_eq (by ring)

section Spectral
variable [DecidableEq n]

/-- A spectral weighted Gram diagonal is the weighted row square sum. -/
theorem weighted_gram_diagonal (V : Matrix m n ℂ) (w : n → ℝ) (i : m) :
    ((V*Matrix.diagonal (fun j => (w j : ℂ))*V.conjTranspose) i i).re =
      ∑ j, w j*‖V i j‖^2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.sq_norm]
  simp [Complex.mul_re,Complex.normSq_apply]
  ring

/-- The exact row Ward identity before multiplying the final Schur lift. -/
theorem spectral_schur_row_ward (x : n → ℝ) (E η ηs : ℝ) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D) (i : m) :
    η*rowEnergy (V*scalarSpectralResolvent x E ηs) i =
      (hermitianImag (D+V*scalarSpectralResolvent x E η*V.conjTranspose) i i).re := by
  rw [hermitianImag_background_sandwich D V _ hD,imaginary_scalarSpectralResolvent,
    weighted_gram_diagonal]
  simp only [rowEnergy,scalarSpectralResolvent,Matrix.mul_diagonal,norm_mul,mul_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [reciprocal_shift_norm_sq]
  rcases hs with rfl | rfl <;> try simp only [neg_sq]
  all_goals ring

/-- Equation (3.19) for actual spectral Schur rows, retaining its diagonal
imaginary-part control rather than a full operator-norm loss. -/
theorem spectral_schur_row_bound [DecidableEq m] (x : n → ℝ) (E η ηs : ℝ)
    (hη : 0 < η) (hs : ηs=η ∨ ηs= -η)
    (D : Matrix m m ℂ) (V : Matrix m n ℂ) (hD : D.conjTranspose=D)
    (d v : ℝ) (hDb : L2ActionBound D.conjTranspose d) (hV : L2ActionBound V v) (i : m) :
    rowEnergy (D+V*scalarSpectralResolvent x E ηs*V.conjTranspose) i ≤
      2*d^2+2*v^2/η*(hermitianImag (D+V*scalarSpectralResolvent x E η*V.conjTranspose) i i).re := by
  have hward := spectral_schur_row_ward x E η ηs hs D V hD i
  have hr : rowEnergy (V*scalarSpectralResolvent x E ηs) i =
      (hermitianImag (D+V*scalarSpectralResolvent x E η*V.conjTranspose) i i).re/η := by
    apply (eq_div_iff hη.ne').mpr
    nlinarith [hward]
  apply (rowEnergy_add_le D _ i).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (rowEnergy_le_action D d hDb i)
    (rowEnergy_mul_right_le _ V.conjTranspose v (by simpa only [Matrix.conjTranspose_conjTranspose] using hV) i))
    (by norm_num)).trans_eq
  rw [hr]
  ring

end Spectral
end PolynomialWigner
