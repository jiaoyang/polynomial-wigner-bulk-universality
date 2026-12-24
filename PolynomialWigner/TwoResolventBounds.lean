import PolynomialWigner.Overlaps
import PolynomialWigner.Covariance
import Mathlib.Tactic.FieldSimp

/-!
# Positive trace and spectral two-resolvent control

The four-sign decomposition (3.17) and the spectral Hilbert--Schmidt identity
(3.18) are exact deterministic statements.  In particular they do not assume
that the regular two-resolvent quantity is already bounded.
-/

noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {n : Type*} [Fintype n]

/-- Expansion into all four sign pairs, before taking a normalized trace. -/
theorem imaginary_four_sign_expansion (Gp Gm B C : Matrix n n ℂ)
    (hstar : Gp.conjTranspose = Gm) :
    hermitianImag Gp * B * hermitianImag Gp * C =
      (1 / 4 : ℂ) • (Gp * B * Gm * C + Gm * B * Gp * C -
        Gp * B * Gp * C - Gm * B * Gm * C) := by
  have hI : ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹ = -(1 / 4 : ℂ) := by
    norm_num [mul_inv_rev, Complex.inv_I]
    calc
      Complex.I * (1 / 2) * (Complex.I * (1 / 2)) = Complex.I ^ 2 * (1 / 4) := by ring
      _ = _ := by norm_num [Complex.I_sq]
  unfold hermitianImag
  rw [hstar]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hI]
  simp only [mul_sub, sub_mul, smul_sub, smul_add, neg_smul]
  module

/-- The trace version of (3.17), valid also with distinct test matrices. -/
theorem imaginary_four_sign_trace (Gp Gm B C : Matrix n n ℂ)
    (hstar : Gp.conjTranspose = Gm) :
    Matrix.trace (hermitianImag Gp * B * hermitianImag Gp * C) =
      (1 / 4 : ℂ) * (Matrix.trace (Gp * B * Gm * C) +
        Matrix.trace (Gm * B * Gp * C) - Matrix.trace (Gp * B * Gp * C) -
        Matrix.trace (Gm * B * Gm * C)) := by
  rw [imaginary_four_sign_expansion Gp Gm B C hstar]
  simp only [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, smul_eq_mul]

/-- Thus four coordinate bounds give the positive-trace bound without
having to bound a full resolvent operator twice. -/
theorem norm_imaginary_trace_le (Gp Gm B C : Matrix n n ℂ)
    (hstar : Gp.conjTranspose = Gm) (Z : ℝ)
    (hpm : ‖Matrix.trace (Gp * B * Gm * C)‖ ≤ Z)
    (hmp : ‖Matrix.trace (Gm * B * Gp * C)‖ ≤ Z)
    (hpp : ‖Matrix.trace (Gp * B * Gp * C)‖ ≤ Z)
    (hmm : ‖Matrix.trace (Gm * B * Gm * C)‖ ≤ Z) :
    ‖Matrix.trace (hermitianImag Gp * B * hermitianImag Gp * C)‖ ≤ Z := by
  rw [imaginary_four_sign_trace Gp Gm B C hstar, norm_mul]
  have h := (norm_sub_le
    (Matrix.trace (Gp * B * Gm * C) + Matrix.trace (Gm * B * Gp * C) -
      Matrix.trace (Gp * B * Gp * C)) (Matrix.trace (Gm * B * Gm * C))).trans
      (add_le_add_right ((norm_sub_le _ _).trans
        (add_le_add_right (norm_add_le _ _) _)) _)
  norm_num at *
  linarith

variable [DecidableEq n]

/-- The Hilbert--Schmidt square of two diagonal resolvents with an arbitrary
matrix between them. -/
theorem diagonal_two_resolvent_hs_sq (a b : n → ℂ) (C : Matrix n n ℂ) :
    overlapHSSq (Matrix.diagonal a * C * Matrix.diagonal b) =
      ∑ i, ∑ j, ‖a i‖ ^ 2 * ‖b j‖ ^ 2 * ‖C i j‖ ^ 2 := by
  unfold overlapHSSq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The exact spectral identity in (3.18).  The two hypotheses express the
scalar Ward identity for either sign of the spectral parameter. -/
theorem spectral_two_resolvent_trace_identity (a b : n → ℂ) (w : n → ℝ)
    (η : ℝ) (C : Matrix n n ℂ)
    (ha : ∀ i, η * ‖a i‖ ^ 2 = w i)
    (hb : ∀ i, η * ‖b i‖ ^ 2 = w i) :
    η ^ 2 * overlapHSSq (Matrix.diagonal a * C * Matrix.diagonal b) =
      (Matrix.trace (Matrix.diagonal (fun i => (w i : ℂ)) * C *
        Matrix.diagonal (fun i => (w i : ℂ)) * C.conjTranspose)).re := by
  rw [diagonal_two_resolvent_hs_sq, diagonal_weight_trace]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  calc
    η ^ 2 * (‖a i‖ ^ 2 * ‖b j‖ ^ 2 * ‖C i j‖ ^ 2) =
        (η * ‖a i‖ ^ 2) * (η * ‖b j‖ ^ 2) * ‖C i j‖ ^ 2 := by ring
    _ = _ := by rw [ha, hb]

/-- Solving the exact identity gives the `η⁻²` factor, with no estimate of
the regular observable hidden in the argument. -/
theorem spectral_two_resolvent_hs_bound (a b : n → ℂ) (w : n → ℝ)
    {η T : ℝ} (hη : 0 < η) (C : Matrix n n ℂ)
    (ha : ∀ i, η * ‖a i‖ ^ 2 = w i)
    (hb : ∀ i, η * ‖b i‖ ^ 2 = w i)
    (htrace : (Matrix.trace (Matrix.diagonal (fun i => (w i : ℂ)) * C *
      Matrix.diagonal (fun i => (w i : ℂ)) * C.conjTranspose)).re ≤ T) :
    overlapHSSq (Matrix.diagonal a * C * Matrix.diagonal b) ≤ T / η ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hη)).mpr
  rw [mul_comm, spectral_two_resolvent_trace_identity a b w η C ha hb]
  exact htrace

/-- The scalar denominator modulus is independent of the resolvent sign. -/
theorem reciprocal_shift_norm_sq (x E η : ℝ) :
    ‖((x : ℂ) - ((E : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ ^ 2 =
      ((x - E) ^ 2 + η ^ 2)⁻¹ := by
  rw [Complex.sq_norm, Complex.normSq_inv]
  congr 1
  simp [Complex.normSq_apply, pow_two]

/-- Equation (3.18) for either sign pair in the actual scalar spectral
resolvents. The hypotheses only choose the two signs. -/
theorem spectral_resolvent_hs_identity (x : n → ℝ) (E η ηs ηt : ℝ)
    (hs : ηs = η ∨ ηs = -η) (ht : ηt = η ∨ ηt = -η)
    (C : Matrix n n ℂ) :
    η ^ 2 * overlapHSSq
      (Matrix.diagonal (fun i => ((x i : ℂ) - ((E : ℂ) + (ηs : ℂ) * Complex.I))⁻¹) * C *
        Matrix.diagonal (fun i => ((x i : ℂ) - ((E : ℂ) + (ηt : ℂ) * Complex.I))⁻¹)) =
      (Matrix.trace
        (Matrix.diagonal (fun i => ((η / ((x i - E) ^ 2 + η ^ 2) : ℝ) : ℂ)) * C *
          Matrix.diagonal (fun i => ((η / ((x i - E) ^ 2 + η ^ 2) : ℝ) : ℂ)) *
          C.conjTranspose)).re := by
  apply spectral_two_resolvent_trace_identity
  · intro i
    rw [reciprocal_shift_norm_sq]
    rcases hs with rfl | rfl <;> simp [neg_sq, div_eq_mul_inv]
  · intro i
    rw [reciprocal_shift_norm_sq]
    rcases ht with rfl | rfl <;> simp [neg_sq, div_eq_mul_inv]

end PolynomialWigner
