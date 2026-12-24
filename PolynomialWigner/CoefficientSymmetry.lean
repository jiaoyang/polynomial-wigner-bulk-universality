import PolynomialWigner.PathMatrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Extracting homogeneous coefficients from operational self-adjointness

Scaling a fixed Hermitian matrix tuple by real scalars gives a polynomial
identity on an infinite set. Its coefficients are therefore conjugate across
the diagonal. This separates the homogeneous degrees without any degree
assumption or substitution of non-Hermitian matrices.
-/
noncomputable section
open scoped BigOperators

namespace PolynomialWigner

/-- Scaling all variables scales a word of length `n` by the `n`th power. -/
theorem matrixWord_scaled {k N : ℕ} (w : List (Fin k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (w.map (fun r => z • X r)).prod = z ^ w.length • (w.map X).prod := by
  induction w with
  | nil => simp
  | cons r w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [pow_succ]

/-- An entry of the scaled matrix polynomial, as an ordinary complex polynomial. -/
def scaledEntryPolynomial {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : Polynomial ℂ :=
  ∑ w ∈ (freeCoefficients p).support,
    Polynomial.monomial w.length (freeCoefficients p w * (w.map X).prod i j)

theorem scaledEntryPolynomial_eval {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (z : ℂ) :
    (scaledEntryPolynomial p X i j).eval z = evalMatrix p (fun r => z • X r) i j := by
  rw [evalMatrix_eq_sum_coefficients]
  simp only [scaledEntryPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial,
    Matrix.sum_apply, matrixWord_scaled, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- The homogeneous matrix coefficient is a finite coefficient sum. -/
theorem scaledEntryPolynomial_coeff {k N : ℕ} (p : NCPolynomial k)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (m : ℕ) :
    (scaledEntryPolynomial p X i j).coeff m =
      ∑ w ∈ (freeCoefficients p).support,
        if w.length = m then freeCoefficients p w * (w.map X).prod i j else 0 := by
  simp [scaledEntryPolynomial, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

/-- Operational self-adjointness gives an identity of ordinary polynomials
for every fixed Hermitian matrix tuple. -/
theorem SelfAdjointPolynomial.scaledEntryPolynomial_conj {k N : ℕ} {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i j : Fin N) :
    scaledEntryPolynomial p X i j = (scaledEntryPolynomial p X j i).map (starRingEnd ℂ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite (Set.range (fun t : ℝ => (t : ℂ))) :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  apply hinf.mono
  rintro z ⟨t, rfl⟩
  have hscaled (r : Fin k) : (((t : ℂ) • X r).conjTranspose) = (t : ℂ) • X r := by
    simp [Matrix.conjTranspose_smul, hX]
  have he := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j)
    (hp N (fun r => (t : ℂ) • X r) hscaled)
  change (scaledEntryPolynomial p X i j).eval (t : ℂ) =
    ((scaledEntryPolynomial p X j i).map (starRingEnd ℂ)).eval (t : ℂ)
  rw [scaledEntryPolynomial_eval, Polynomial.eval_map]
  have hstar : (starRingEnd ℂ) (t : ℂ) = (t : ℂ) := by simp
  conv_rhs => rw [← hstar, Polynomial.eval₂_at_apply]
  rw [scaledEntryPolynomial_eval]
  exact he.symm

theorem SelfAdjointPolynomial.homogeneous_coefficient_hermitian {k N : ℕ}
    {p : NCPolynomial k} (hp : SelfAdjointPolynomial p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r)
    (i j : Fin N) (m : ℕ) :
    (scaledEntryPolynomial p X i j).coeff m =
      star ((scaledEntryPolynomial p X j i).coeff m) := by
  rw [hp.scaledEntryPolynomial_conj X hX i j, Polynomial.coeff_map]
  rfl

/-- Hermitian variables reverse a matrix word under conjugate transpose. -/
theorem matrixWord_conjTranspose {k N : ℕ} (w : List (Fin k))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r, (X r).conjTranspose = X r) :
    ((w.map X).prod).conjTranspose = (w.reverse.map X).prod := by
  rw [Matrix.conjTranspose_list_prod]
  simp [List.map_map, Function.comp_def, hX, List.map_reverse]

/-- The selected path endpoint extracts a free coefficient of the polynomial. -/
theorem scaledEntryPolynomial_path_coeff {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) :
    (scaledEntryPolynomial p (wordPathMatrix w) 0 (Fin.last w.length)).coeff w.length =
      freeCoefficients p w := by
  classical
  rw [scaledEntryPolynomial_coeff, Finset.sum_eq_single w]
  · simp [wordPathMatrix_extract w w rfl]
  · intro v _ hv
    by_cases hlen : v.length = w.length
    · simp [hlen, wordPathMatrix_extract w v hlen, hv]
    · simp [hlen]
  · intro hw
    simp [Finsupp.not_mem_support_iff.mp hw]

/-- Reading the same path backwards extracts the reversed word. -/
theorem wordPathMatrix_extract_reverse {k : ℕ} (w v : List (Fin k))
    (h : v.length = w.length) :
    (v.map (wordPathMatrix w)).prod (Fin.last w.length) 0 =
      if v = w.reverse then 1 else 0 := by
  have he := congrArg (fun M : Matrix (Fin (w.length + 1)) (Fin (w.length + 1)) ℂ =>
    M 0 (Fin.last w.length))
    (matrixWord_conjTranspose v (wordPathMatrix w) (wordPathMatrix_hermitian w))
  change star ((v.map (wordPathMatrix w)).prod (Fin.last w.length) 0) =
    (v.reverse.map (wordPathMatrix w)).prod 0 (Fin.last w.length) at he
  rw [wordPathMatrix_extract w v.reverse (by simpa using h)] at he
  have he' := congrArg star he
  simpa [List.reverse_eq_iff] using he'

theorem scaledEntryPolynomial_path_reverse_coeff {k : ℕ} (p : NCPolynomial k)
    (w : List (Fin k)) :
    (scaledEntryPolynomial p (wordPathMatrix w) (Fin.last w.length) 0).coeff w.length =
      freeCoefficients p w.reverse := by
  classical
  rw [scaledEntryPolynomial_coeff, Finset.sum_eq_single w.reverse]
  · rw [if_pos (List.length_reverse (as := w)), wordPathMatrix_extract_reverse w w.reverse (by simp)]
    simp
  · intro v _ hv
    by_cases hlen : v.length = w.length
    · simp [hlen, wordPathMatrix_extract_reverse w v hlen, hv]
    · simp [hlen]
  · intro hw
    simp [Finsupp.not_mem_support_iff.mp hw]

/-- Operational self-adjointness in every matrix size implies the exact
conjugate-reversal identity for every free-polynomial coefficient. -/
theorem SelfAdjointPolynomial.coefficient_reverse {k : ℕ} {p : NCPolynomial k}
    (hp : SelfAdjointPolynomial p) (w : List (Fin k)) :
    freeCoefficients p w = star (freeCoefficients p w.reverse) := by
  have he := hp.homogeneous_coefficient_hermitian (wordPathMatrix w)
    (wordPathMatrix_hermitian w) 0 (Fin.last w.length) w.length
  rwa [scaledEntryPolynomial_path_coeff, scaledEntryPolynomial_path_reverse_coeff] at he

/-- Conjugate-reversal symmetry is also sufficient for operational
self-adjointness, so the two notions agree exactly. -/
theorem selfAdjointPolynomial_of_coefficient_reverse {k : ℕ} (p : NCPolynomial k)
    (hp : ∀ w, freeCoefficients p w = star (freeCoefficients p w.reverse)) :
    SelfAdjointPolynomial p := by
  classical
  intro N X hX
  rw [evalMatrix_eq_sum_coefficients, Matrix.conjTranspose_sum]
  apply Finset.sum_bij (fun w _ => w.reverse)
  · intro w hw
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have he := hp w
    rw [hz, star_zero] at he
    exact Finsupp.mem_support_iff.mp hw he
  · intro w hw v hv he
    exact List.reverse_injective he
  · intro w hw
    refine ⟨w.reverse, ?_, by simp⟩
    apply Finsupp.mem_support_iff.mpr
    intro hz
    have he := hp w
    rw [hz, star_zero] at he
    exact Finsupp.mem_support_iff.mp hw he
  · intro w hw
    rw [Matrix.conjTranspose_smul, matrixWord_conjTranspose w X hX]
    have he : star (freeCoefficients p w) = freeCoefficients p w.reverse := by
      rw [hp w, star_star]
    rw [he]

theorem selfAdjointPolynomial_iff_coefficient_reverse {k : ℕ} (p : NCPolynomial k) :
    SelfAdjointPolynomial p ↔
      ∀ w, freeCoefficients p w = star (freeCoefficients p w.reverse) :=
  ⟨fun hp => hp.coefficient_reverse, selfAdjointPolynomial_of_coefficient_reverse p⟩

end PolynomialWigner
