import PolynomialWigner.Nilpotent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.Matrix.Kronecker

/-! Theorem 3.11(c). The test at size m alone suffices. -/
noncomputable section
open Polynomial
namespace PolynomialWigner.Paper45
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nilpotent_of_det_one_sub_smul (M : Matrix ι ι ℂ)
    (h : ∀ t : ℂ, (1 - t • M).det ≠ 0) : IsNilpotent M := by
  have he (t : ℂ) : eval t M.charpolyRev = (1 - t • M).det := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite, Matrix.smul_apply]
    exact mul_comm _ _
  have hd : M.charpolyRev.degree = 0 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root _ hn
    exact h t ((he t).symm.trans ht)
  have hr : M.charpoly.reverse = 1 := by
    rw [M.reverse_charpoly, eq_C_of_degree_eq_zero hd, coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev, map_one]
  have hc : M.charpoly = X ^ M.charpoly.natDegree := by
    rw [← reflect_one, ← hr, reverse]
    ext i
    rw [coeff_reflect, coeff_reflect, revAt_invol]
  refine ⟨M.charpoly.natDegree, ?_⟩
  have hh := M.aeval_self_charpoly
  rw [hc, map_pow, aeval_X] at hh
  exact hh

def doubled (A : Matrix ι ι ℂ) := Matrix.kronecker A (A.map (starRingEnd ℂ))

omit [DecidableEq ι] in
theorem doubled_mul (A B : Matrix ι ι ℂ) : doubled (A*B) = doubled A * doubled B := by
  unfold doubled
  rw [Matrix.map_mul]
  exact Matrix.mul_kronecker_mul _ _ _ _

variable {k : ℕ} (B : Fin k → Matrix ι ι ℂ)

def transfer := ∑ r, doubled (B r)

theorem transfer_succ (A : Matrix ι ι ℂ) (n : ℕ) :
    doubled A * transfer B ^ (n+1) = ∑ r, doubled (A * B r) * transfer B ^ n := by
  rw [pow_succ', ← Matrix.mul_assoc]
  simp only [transfer, Finset.mul_sum, Finset.sum_mul, doubled_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem doubled_entry (A : Matrix ι ι ℂ) (i j : ι) :
    (doubled A (i,i) (j,j)).re = ‖A i j‖^2 := by
  simp [doubled, Matrix.kroneckerMap_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

theorem transfer_nonneg (n : ℕ) (A : Matrix ι ι ℂ) (i j : ι) :
    0 ≤ ((doubled A * transfer B ^ n) (i,i) (j,j)).re := by
  induction n generalizing A with
  | zero => simp only [pow_zero, Matrix.mul_one, doubled_entry, sq_nonneg]
  | succ n ih =>
    rw [transfer_succ, Matrix.sum_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun r _ => ih (A * B r)

theorem word_le_transfer (w : List (Fin k)) (A : Matrix ι ι ℂ) (i j : ι) :
    ‖(A * wordProduct B w) i j‖^2 ≤
      ((doubled A * transfer B ^ w.length) (i,i) (j,j)).re := by
  induction w generalizing A with
  | nil => simp [wordProduct, doubled_entry]
  | cons r w ih =>
    rw [List.length_cons, transfer_succ, Matrix.sum_apply, Complex.re_sum]
    have h : wordProduct B (r::w) = B r * wordProduct B w := by simp [wordProduct]
    rw [h, ← Matrix.mul_assoc]
    exact (ih (A * B r)).trans (Finset.single_le_sum
      (fun a _ => transfer_nonneg B w.length (A * B a) i j) (Finset.mem_univ r))

/-- Theorem 3.11(c), with no assumption of a formal polynomial inverse. -/
theorem allSizeNilpotence {m : ℕ} (A : Fin k → Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ (n : ℕ) (X : Fin k → Matrix (Fin n) (Fin n) ℂ),
      (1 - ∑ r, Matrix.kronecker (A r) (X r)).det ≠ 0) :
    ∃ n : ℕ, JointlyNilpotentAt A n := by
  have hn : IsNilpotent (transfer A) := by
    apply nilpotent_of_det_one_sub_smul
    intro t
    simpa only [transfer, doubled, Matrix.kronecker, Finset.smul_sum, Matrix.kronecker_smul] using
      h m (fun r => t • ((A r).map (starRingEnd ℂ)))
  obtain ⟨n,hn⟩ := hn
  refine ⟨n, ?_⟩
  intro w hw
  ext i j
  have hb := word_le_transfer A w 1 i j
  rw [hw, hn, Matrix.mul_zero, Matrix.zero_apply, Complex.zero_re, Matrix.one_mul] at hb
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _)))

#print axioms allSizeNilpotence
end PolynomialWigner.Paper45
