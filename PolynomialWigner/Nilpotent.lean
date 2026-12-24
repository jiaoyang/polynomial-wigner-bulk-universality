import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.ConjTranspose
import Mathlib.Logic.Function.Iterate

/-!
# Nilpotency and stability at infinity

This file proves the finite algebraic part of Section 2.3, equations (2.24)--(2.25),
of `polynomial_wigner_bulk_universality_simplified.pdf`.

* A jointly nilpotent family of Kraus matrices gives a nilpotent Kraus map.
* If `T ^ n = 0`, then the finite geometric sum is a two-sided inverse of `1 - T`.

These statements do not assert the analytic limit of the physical Dyson solution,
algebraicity, or the absence of all but finitely many bad energies.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators

section FiniteGeometricInverse

variable {R : Type*} [Ring R]

/-- The explicit inverse candidate for a nilpotent perturbation of the identity. -/
def finiteGeometricSum (x : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, x ^ j

/-- Right multiplication telescopes even in a noncommutative ring. -/
theorem finiteGeometricSum_mul_one_sub (x : R) (n : ℕ) :
    finiteGeometricSum x n * (1 - x) = 1 - x ^ n := by
  exact geom_sum_mul_neg x n

/-- Left multiplication telescopes even in a noncommutative ring. -/
theorem one_sub_mul_finiteGeometricSum (x : R) (n : ℕ) :
    (1 - x) * finiteGeometricSum x n = 1 - x ^ n := by
  exact mul_neg_geom_sum x n

theorem finiteGeometricSum_right_inverse {x : R} {n : ℕ} (h : x ^ n = 0) :
    finiteGeometricSum x n * (1 - x) = 1 := by
  rw [finiteGeometricSum_mul_one_sub, h, sub_zero]

theorem finiteGeometricSum_left_inverse {x : R} {n : ℕ} (h : x ^ n = 0) :
    (1 - x) * finiteGeometricSum x n = 1 := by
  rw [one_sub_mul_finiteGeometricSum, h, sub_zero]

/-- A unit with an explicitly specified inverse; no choice of inverse is hidden. -/
def oneSubUnitOfPowEqZero (x : R) (n : ℕ) (h : x ^ n = 0) : Rˣ where
  val := 1 - x
  inv := finiteGeometricSum x n
  val_inv := finiteGeometricSum_left_inverse h
  inv_val := finiteGeometricSum_right_inverse h

theorem isUnit_one_sub_of_pow_eq_zero {x : R} {n : ℕ} (h : x ^ n = 0) :
    IsUnit (1 - x) :=
  ⟨oneSubUnitOfPowEqZero x n h, rfl⟩

end FiniteGeometricInverse

section EndomorphismInverse

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Equation (2.25)'s invertibility conclusion at infinity, conditional only on
the nilpotency established in (2.24). Multiplication here means composition. -/
theorem nilpotent_stability_inverse (T : Module.End 𝕜 V) (n : ℕ) (h : T ^ n = 0) :
    (1 - T) * finiteGeometricSum T n = 1 ∧
      finiteGeometricSum T n * (1 - T) = 1 :=
  ⟨finiteGeometricSum_left_inverse h, finiteGeometricSum_right_inverse h⟩

/-- In particular the limiting same-sign stability map is a unit. -/
theorem nilpotent_stability_isUnit (T : Module.End 𝕜 V) (n : ℕ) (h : T ^ n = 0) :
    IsUnit (1 - T) :=
  isUnit_one_sub_of_pow_eq_zero h

end EndomorphismInverse

section KrausNilpotency

variable {ι R : Type*} [Fintype ι] [Ring R] [StarRing R]

/-- The ordered product of a word in a possibly noncommuting family. -/
def wordProduct (A : ι → R) (w : List ι) : R :=
  (w.map A).prod

/-- Every ordered product of exactly `n` members vanishes. -/
def JointlyNilpotentAt (A : ι → R) (n : ℕ) : Prop :=
  ∀ w : List ι, w.length = n → wordProduct A w = 0

/-- The completely positive map's algebraic formula; positivity is not needed
for this nilpotency lemma. -/
def krausMap (A : ι → R) (x : R) : R :=
  ∑ i, A i * x * star (A i)

/-- The equality between the two formulas for `T∞` in equation (2.24). -/
theorem krausMap_mul_selfadjoint (M : R) (K : ι → R)
    (hM : star M = M) (hK : ∀ i, star (K i) = K i) (x : R) :
    krausMap (fun i => M * K i) x = M * (∑ i, K i * x * K i) * M := by
  simp only [krausMap, star_mul, hM, hK, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- A left annihilator of all length-`n` words annihilates the `n`th Kraus iterate.
This proves the needed expansion without assuming that the matrices commute. -/
theorem left_mul_kraus_iterate_eq_zero (A : ι → R) (n : ℕ) :
    ∀ b : R,
      (∀ w : List ι, w.length = n → b * wordProduct A w = 0) →
      ∀ x : R, b * (krausMap A)^[n] x = 0 := by
  induction n with
  | zero =>
      intro b hb x
      have hb0 : b = 0 := by
        simpa [wordProduct] using hb [] rfl
      simp [hb0]
  | succ n ih =>
      intro b hb x
      rw [Function.iterate_succ_apply']
      simp only [krausMap, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : (b * A i) * (krausMap A)^[n] x = 0 := by
        apply ih (b * A i)
        intro w hw
        have hword := hb (i :: w) (by simp [hw])
        simpa [wordProduct, mul_assoc] using hword
      calc
        b * (A i * (krausMap A)^[n] x * star (A i)) =
            ((b * A i) * (krausMap A)^[n] x) * star (A i) := by
              simp only [mul_assoc]
        _ = 0 := by rw [hz, zero_mul]

/-- Algebraic content of equation (2.24): joint nilpotency passes to the Kraus map. -/
theorem kraus_iterate_eq_zero_of_jointlyNilpotentAt
    (A : ι → R) (n : ℕ) (h : JointlyNilpotentAt A n) (x : R) :
    (krausMap A)^[n] x = 0 := by
  have hh : ∀ w : List ι, w.length = n → (1 : R) * wordProduct A w = 0 := by
    intro w hw
    simpa using h w hw
  simpa using left_mul_kraus_iterate_eq_zero A n 1 hh x

end KrausNilpotency

section MatrixKrausEndomorphism

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The Kraus map on complex internal matrices, as a complex-linear endomorphism. -/
def matrixKrausEnd (A : ι → Matrix (Fin d) (Fin d) ℂ) :
    Module.End ℂ (Matrix (Fin d) (Fin d) ℂ) where
  toFun := krausMap A
  map_add' := by
    intro X Y
    simp only [krausMap, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    simp only [krausMap, mul_smul_comm, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- Equation (2.24), now stated as equality in the ring of linear endomorphisms. -/
theorem matrixKrausEnd_pow_eq_zero
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (h : JointlyNilpotentAt A n) :
    matrixKrausEnd A ^ n = 0 := by
  apply LinearMap.ext
  intro X
  rw [Module.End.pow_apply]
  exact kraus_iterate_eq_zero_of_jointlyNilpotentAt A n h X

/-- The explicit inverse of `I - T∞` used in the nonvanishing-at-infinity argument. -/
theorem matrixKraus_stability_inverse
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (h : JointlyNilpotentAt A n) :
    (1 - matrixKrausEnd A) * finiteGeometricSum (matrixKrausEnd A) n = 1 ∧
      finiteGeometricSum (matrixKrausEnd A) n * (1 - matrixKrausEnd A) = 1 :=
  nilpotent_stability_inverse (matrixKrausEnd A) n (matrixKrausEnd_pow_eq_zero A n h)

end MatrixKrausEndomorphism

end PolynomialWigner
