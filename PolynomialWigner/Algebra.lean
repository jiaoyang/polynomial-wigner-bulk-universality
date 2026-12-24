import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact algebra for polynomial Wigner universality

This file proves algebraic identities used in Sections 2 and 4 of the article.
The identities are proved over actual rings, vector spaces, and complex matrices.
No analytic local law, probabilistic estimate, or bulk-characterization theorem
is asserted here.
-/

noncomputable section

namespace PolynomialWigner

section InverseIdentities

variable {A : Type*} [Ring A]

/-- The inverse-difference identity, using only the two inverse identities
that are needed.  This is the algebra behind (2.8). -/
theorem inverse_difference (Lz Lw Gz Gw : A)
    (hz : Gz * Lz = 1) (hw : Lw * Gw = 1) :
    Gz - Gw = Gz * (Lw - Lz) * Gw := by
  calc
    Gz - Gw = Gz * (Lw * Gw) - (Gz * Lz) * Gw := by rw [hz, hw]; simp
    _ = Gz * (Lw - Lz) * Gw := by noncomm_ring

variable [Algebra ℂ A]

/-- Generalized resolvent identity for the linear pencil `L(z)=K-zJ`.
The matrix `J` need not be invertible. -/
theorem resolvent_identity (Lz Lw Gz Gw J : A) (z w : ℂ)
    (hz : Gz * Lz = 1) (hw : Lw * Gw = 1)
    (hL : Lw - Lz = (z - w) • J) :
    Gz - Gw = (z - w) • (Gz * J * Gw) := by
  rw [inverse_difference Lz Lw Gz Gw hz hw, hL]
  simp only [mul_smul_comm, smul_mul_assoc]

/-- Resolvent identity with the affine pencil written explicitly. -/
theorem pencil_resolvent_identity (K J Gz Gw : A) (z w : ℂ)
    (hz : Gz * (K - z • J) = 1) (hw : (K - w • J) * Gw = 1) :
    Gz - Gw = (z - w) • (Gz * J * Gw) := by
  apply resolvent_identity (K - z • J) (K - w • J) Gz Gw J z w hz hw
  rw [sub_smul]
  abel

/-- Subtracting two Dyson equations gives the mixed density fixed direction,
as in (2.17).  At a bulk boundary the scalar `a` is `2i` and the jump is
`M₊-M₋=2iP`.  Applying the theorem with the two branches interchanged gives
the opposite ordering as well. -/
theorem mixed_density_fixed (S : A →ₗ[ℂ] A) (K Mplus Mminus P : A)
    (a : ℂ) (ha : a ≠ 0)
    (hplus : Mplus * (K - S Mplus) = 1)
    (hminus : (K - S Mminus) * Mminus = 1)
    (hjump : Mplus - Mminus = a • P) :
    P = Mplus * S P * Mminus := by
  have hL : (K - S Mminus) - (K - S Mplus) = a • S P := by
    calc
      (K - S Mminus) - (K - S Mplus) = S (Mplus - Mminus) := by
        rw [map_sub]
        abel
      _ = a • S P := by rw [hjump, map_smul]
  have h := inverse_difference (K - S Mplus) (K - S Mminus)
    Mplus Mminus hplus hminus
  rw [hjump, hL, mul_smul_comm, smul_mul_assoc] at h
  have hc := congrArg (fun T : A => a⁻¹ • T) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hc

/-- Algebraic generalized Ward identity.  The left hand side is the
imaginary part of `G`; for `L(z)=H-zJ`, the hypothesis on `L` is exactly
`L(z)*-L(z)=2i(Im z)J`.  Positivity or norm estimates are separate issues. -/
theorem generalized_ward_identity [StarRing A] (L G J : A) (η : ℝ)
    (hG : G * L = 1)
    (hL : star L - L = (2 * Complex.I * (η : ℂ)) • J) :
    (2 * Complex.I)⁻¹ • (G - star G) = (η : ℂ) • (G * J * star G) := by
  have hstar : star L * star G = 1 := by
    simpa only [star_mul, star_one] using congrArg star hG
  have h := inverse_difference L (star L) G (star G) hG hstar
  rw [hL, mul_smul_comm, smul_mul_assoc] at h
  rw [h, smul_smul]
  have hc : (2 * Complex.I)⁻¹ * (2 * Complex.I * (η : ℂ)) = (η : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero), one_mul]
  rw [hc]

end InverseIdentities

section RegularProjection

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Remove the component in direction `P` measured by the linear functional
`ell`.  For regular observables one uses `ell(A)=tr(P A)` and direction `J`.
For the matrix density decomposition the direction is instead the density
matrix itself. -/
def regularPart (ell : V →ₗ[ℂ] ℂ) (P R : V) : V :=
  R - (ell R / ell P) • P

theorem regularPart_annihilated (ell : V →ₗ[ℂ] ℂ) (P R : V)
    (hP : ell P ≠ 0) : ell (regularPart ell P R) = 0 := by
  simp [regularPart, hP]

/-- Exact decomposition into the distinguished direction and a regular part. -/
theorem direction_add_regularPart (ell : V →ₗ[ℂ] ℂ) (P R : V) :
    (ell R / ell P) • P + regularPart ell P R = R := by
  simp [regularPart]

theorem regularPart_eq_self_iff (ell : V →ₗ[ℂ] ℂ) (P R : V)
    (hP : ell P ≠ 0) : regularPart ell P R = R ↔ ell R = 0 := by
  constructor
  · intro h
    rw [← h]
    exact regularPart_annihilated ell P R hP
  · intro h
    simp [regularPart, h]

theorem regularPart_idempotent (ell : V →ₗ[ℂ] ℂ) (P R : V)
    (hP : ell P ≠ 0) :
    regularPart ell P (regularPart ell P R) = regularPart ell P R := by
  exact (regularPart_eq_self_iff ell P _ hP).2 (regularPart_annihilated ell P R hP)

/-- A pure density direction has no regular component. -/
theorem regularPart_smul_direction (ell : V →ₗ[ℂ] ℂ) (P : V) (a : ℂ)
    (hP : ell P ≠ 0) : regularPart ell P (a • P) = 0 := by
  simp [regularPart, hP]

/-- The coefficient of the distinguished direction and the regular remainder
are uniquely fixed by the decomposition. -/
theorem regular_decomposition_unique (ell : V →ₗ[ℂ] ℂ) (P R Q : V) (a : ℂ)
    (hP : ell P ≠ 0) (hQ : ell Q = 0) (hR : R = a • P + Q) :
    a = ell R / ell P ∧ Q = regularPart ell P R := by
  have he : ell R = a * ell P := by rw [hR]; simp [hQ]
  have ha : ell R / ell P = a := by rw [he]; simp [hP]
  constructor
  · exact ha.symm
  · rw [regularPart, ha, hR]
    abel

end RegularProjection

section QuadraticRoots

/-- A complex quadratic with roots `i` and `-i` is exactly `a(t²+1)`.
In particular, this theorem also covers the degenerate case `a=0`. -/
theorem quadratic_roots_I_negI (a b c : ℂ)
    (hplus : a * Complex.I ^ 2 + b * Complex.I + c = 0)
    (hminus : a * (-Complex.I) ^ 2 + b * (-Complex.I) + c = 0)
    (t : ℂ) : a * t ^ 2 + b * t + c = a * (t ^ 2 + 1) := by
  simp only [neg_sq, Complex.I_sq, mul_neg_one, mul_neg] at hplus hminus
  have hc : c = a := by linear_combination (1 / 2 : ℂ) * hplus + (1 / 2 : ℂ) * hminus
  have hbI : b * Complex.I = 0 := by linear_combination hplus - hc
  have hb : b = 0 := (mul_eq_zero.mp hbI).resolve_right Complex.I_ne_zero
  rw [hb, hc]
  ring

end QuadraticRoots

section Matrices

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The variance operator `S[R]=∑ᵣ Kᵣ R Kᵣ`, as a complex linear map. -/
def varianceMap (K : κ → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun R := ∑ r, K r * R * K r
  map_add' R T := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a R := by simp [mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

/-- The trace pairing is symmetric with respect to the variance map.
No self-adjointness assumption is needed for this algebraic identity. -/
theorem varianceMap_trace_symmetry (K : κ → Matrix ι ι ℂ)
    (R T : Matrix ι ι ℂ) :
    Matrix.trace (varianceMap K R * T) = Matrix.trace (R * varianceMap K T) := by
  change Matrix.trace ((∑ r, K r * R * K r) * T) =
    Matrix.trace (R * ∑ r, K r * T * K r)
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simpa only [mul_assoc] using Matrix.trace_mul_comm (K r) (R * K r * T)

/-- The scalar Schwinger--Dyson defect from (4.21), with an arbitrary
constant term.  In the article the constant is the internal dimension. -/
def quadraticDefect (c : ℂ) (K : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (T : Matrix ι ι ℂ) : ℂ :=
  c - Matrix.trace (K * T) + Matrix.trace (S T * T)

/-- A matrix solution of the Dyson equation has zero scalar defect. -/
theorem quadraticDefect_zero_of_dyson (K M : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hDyson : (K - S M) * M = 1) :
    quadraticDefect (Fintype.card ι : ℂ) K S M = 0 := by
  have htr := congrArg Matrix.trace hDyson
  simp only [sub_mul, Matrix.trace_sub, Matrix.trace_one] at htr
  unfold quadraticDefect
  linear_combination -htr

omit [DecidableEq ι] in
/-- Expansion of the matrix defect on an affine complex line. -/
theorem quadraticDefect_affine (c : ℂ) (K U P : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (t : ℂ) :
    quadraticDefect c K S (U + t • P) =
      Matrix.trace (S P * P) * t ^ 2 +
      (-Matrix.trace (K * P) + Matrix.trace (S U * P) +
        Matrix.trace (S P * U)) * t + quadraticDefect c K S U := by
  simp only [quadraticDefect, map_add, map_smul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- The exact deterministic quadratic (4.32), derived from the two boundary
Dyson identities.  The coefficient is exactly `tr(S[P] P)`.

Positivity of this coefficient and existence of the boundary matrices are
analytic inputs, and are deliberately not claimed by this algebraic theorem. -/
theorem deterministic_quadratic (K U P : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hplus : (K - S (U + Complex.I • P)) * (U + Complex.I • P) = 1)
    (hminus : (K - S (U + (-Complex.I) • P)) * (U + (-Complex.I) • P) = 1)
    (t : ℂ) :
    quadraticDefect (Fintype.card ι : ℂ) K S (U + t • P) =
      Matrix.trace (S P * P) * (t ^ 2 + 1) := by
  have hp := quadraticDefect_zero_of_dyson K (U + Complex.I • P) S hplus
  have hm := quadraticDefect_zero_of_dyson K (U + (-Complex.I) • P) S hminus
  rw [quadraticDefect_affine] at hp hm ⊢
  exact quadratic_roots_I_negI _ _ _ hp hm t

omit [DecidableEq ι] in
/-- Exact quadratic expansion around a matrix `T`.  This is the nonlinear
remainder calculation in (4.34). -/
theorem quadraticDefect_add (c : ℂ) (K T R : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hS : ∀ A B, Matrix.trace (S A * B) = Matrix.trace (A * S B)) :
    quadraticDefect c K S (T + R) = quadraticDefect c K S T +
      Matrix.trace ((-K + (2 : ℂ) • S T) * R) + Matrix.trace (S R * R) := by
  have hcross : Matrix.trace (S R * T) = Matrix.trace (S T * R) := by
    rw [hS R T, Matrix.trace_mul_comm]
  simp only [quadraticDefect, map_add, mul_add, add_mul, Matrix.trace_add,
    neg_mul, Matrix.trace_neg, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [hcross]
  ring

omit [DecidableEq ι] in
/-- The spectral parameter enters the scalar defect linearly. -/
theorem quadraticDefect_shift (c δ : ℂ) (K J T : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    quadraticDefect c (K - δ • J) S T =
      quadraticDefect c K S T + δ * Matrix.trace (J * T) := by
  simp only [quadraticDefect, sub_mul, Matrix.trace_sub, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- Full exact identity (4.34).  Its probabilistic error estimate is a
separate statement: the present theorem makes no stochastic assumptions. -/
theorem deterministic_quadratic_remainder (K J U P R : Matrix ι ι ℂ)
    (S : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hS : ∀ A B, Matrix.trace (S A * B) = Matrix.trace (A * S B))
    (hplus : (K - S (U + Complex.I • P)) * (U + Complex.I • P) = 1)
    (hminus : (K - S (U + (-Complex.I) • P)) * (U + (-Complex.I) • P) = 1)
    (t δ : ℂ) :
    quadraticDefect (Fintype.card ι : ℂ) (K - δ • J) S (U + t • P + R) =
      Matrix.trace (S P * P) * (t ^ 2 + 1) +
      δ * Matrix.trace (J * (U + t • P + R)) +
      Matrix.trace ((-K + (2 : ℂ) • S (U + t • P)) * R) +
      Matrix.trace (S R * R) := by
  rw [quadraticDefect_shift, quadraticDefect_add _ _ _ _ _ hS,
    deterministic_quadratic _ _ _ _ hplus hminus]
  ring

end Matrices

end PolynomialWigner
