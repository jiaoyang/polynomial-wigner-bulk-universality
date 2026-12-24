import PolynomialWigner.Model
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix

/-! Concrete matrix definitions of the deterministic conditions (R) and (S).
Internal dimension is `d+1`, so the distinguished index zero always exists.
Only definitions are supplied here: generic regularity is an explicit unproved input in Main.
-/

noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter

namespace PolynomialWigner

/- We use mathlib's entrywise supremum matrix norm. Internal dimension is fixed, so
existence of a uniform bound is equivalent to the operator-norm formulation. -/
attribute [local instance] Matrix.normedAddCommGroup

abbrev InternalMatrix (d : ℕ) := Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ

def distinguished (d : ℕ) : InternalMatrix d :=
  fun a b => if a = 0 ∧ b = 0 then 1 else 0

structure Pencil (k d : ℕ) where
  K₀ : InternalMatrix d
  K : Fin k → InternalMatrix d
  hermitian₀ : K₀.conjTranspose = K₀
  hermitian : ∀ r, (K r).conjTranspose = K r

def Pencil.constant {k d} (L : Pencil k d) (z : ℂ) : InternalMatrix d :=
  L.K₀ - z • distinguished d

def Pencil.variance {k d} (L : Pencil k d) (R : InternalMatrix d) : InternalMatrix d :=
  ∑ r, L.K r * R * L.K r

def Pencil.stability {k d} (L : Pencil k d) (M₁ M₂ R : InternalMatrix d) : InternalMatrix d :=
  R - M₁ * L.variance R * M₂

/-- A bounded two-sided inverse, without selecting a totalized inverse of a singular map. -/
def StableWithBound {d} (B : InternalMatrix d → InternalMatrix d) (C : ℝ) : Prop :=
  ∃ Q : InternalMatrix d → InternalMatrix d,
    (∀ R, Q (B R) = R) ∧ (∀ R, B (Q R) = R) ∧ (∀ R, ‖Q R‖ ≤ C * ‖R‖)

structure DysonData {k d} (L : Pencil k d) where
  M : ℂ → InternalMatrix d
  invertible : ∀ z : ℂ, z.im ≠ 0 → (M z).det ≠ 0
  dyson : ∀ z : ℂ, z.im ≠ 0 → (M z)⁻¹ = L.constant z - L.variance (M z)
  reflection : ∀ z, M (star z) = (M z).conjTranspose

structure BoundaryData (d : ℕ) where
  U : InternalMatrix d
  P : InternalMatrix d
  hermitianU : U.conjTranspose = U
  hermitianP : P.conjTranspose = P
  positiveP : P.PosSemidef
  sigma_pos : 0 < (P 0 0).re

def BoundaryData.sigma {d} (b : BoundaryData d) : ℝ := (b.P 0 0).re
def BoundaryData.plus {d} (b : BoundaryData d) : InternalMatrix d := b.U + Complex.I • b.P
def BoundaryData.minus {d} (b : BoundaryData d) : InternalMatrix d := b.U - Complex.I • b.P
def BoundaryData.center {d} (b : BoundaryData d) : ℝ := (b.U 0 0).re / b.sigma

/-- The all-height formulation in Definition 2.3. The finite-dimensional matrix norm is
equivalent to the norm used in the article; constants are not fixed numerically. -/
def ConditionR {k d} {L : Pencil k d} (D : DysonData L) (E : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ, |z.re - E| < δ → 0 < z.im →
    ‖D.M z‖ ≤ C ∧ ‖(D.M z)⁻¹‖ ≤ C * (1 + ‖z‖) ∧
      StableWithBound (L.stability (D.M z) (D.M z)) C

/-- The *normalized pencil* tuple, not the coefficient tuple alone (2.38). -/
def NormalizedIrreducible {k d} (L : Pencil k d) (E : ℝ) : Prop :=
  (L.constant E).det ≠ 0 ∧
  ∀ W : Submodule ℂ (Fin (d + 1) → ℂ),
    (∀ r v, v ∈ W → ((L.constant E)⁻¹ * L.K r).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

def ConditionS {k d} (L : Pencil k d) (b : BoundaryData d) : Prop :=
  (∀ R, L.stability b.plus b.minus R = 0 ↔ ∃ c : ℂ, R = c • b.P) ∧
  (∀ R, L.stability b.minus b.plus R = 0 ↔ ∃ c : ℂ, R = c • b.P) ∧
  0 < (Matrix.trace (L.variance b.P * b.P)).re ∧
  (Matrix.trace (L.variance b.P * b.P)).im = 0

def RegularAt {k d} {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (b : BoundaryData d) : Prop :=
  ConditionR D E ∧ ConditionS L b ∧
  Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
    (𝓝[>] 0) (𝓝 b.plus)

/-- Equation (2.3) evaluated at a finite matrix tuple, with the product index `(a,i)`. -/
def Pencil.evaluate {k d N} (L : Pencil k d) (z : ℂ)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (d + 1) × Fin N) (Fin (d + 1) × Fin N) ℂ :=
  fun ai bj => L.constant z ai.1 bj.1 * (if ai.2 = bj.2 then 1 else 0) -
    ∑ r, L.K r ai.1 bj.1 * X r ai.2 bj.2

/-- A concrete Schur-realization obligation. Constructing a minimal polynomial pencil with
polynomial auxiliary inverse is additional work, not silently asserted by this definition. -/
def Pencil.Realizes {k d} (L : Pencil k d) (p : NCPolynomial k) : Prop :=
  ∀ N (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ),
    (∀ r, (X r).conjTranspose = X r) → z.im ≠ 0 →
      (L.evaluate z X).det ≠ 0 ∧ ∀ i j,
        (L.evaluate z X)⁻¹ (0, i) (0, j) = (evalMatrix p X - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ i j

end PolynomialWigner
