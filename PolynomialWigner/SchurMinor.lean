import PolynomialWigner.OperatorSchur
import PolynomialWigner.PhysicalBlocks
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact leave-one-out resolvent identities over noncommutative block rings.
These are the algebraic self-consistency equations used before probabilistic
quadratic-form estimates in the ordinary local-law argument. -/
noncomputable section
open scoped BigOperators Matrix
namespace PolynomialWigner
set_option maxHeartbeats 800000

section BlockRing
variable {R m n : Type*} [Ring R] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n]

/-- Gaussian elimination of the lower inverse block; no determinant or
commutativity assumption is used. -/
theorem inverse_lower_block_eq (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R)
    (hLG : Matrix.fromBlocks A B C D * G = 1) (hQD : Q * D = 1) :
    G.toBlocks₂₁ = -(Q * C * G.toBlocks₁₁) := by
  have h := congrArg Matrix.toBlocks₂₁ hLG
  rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at h
  simp only [Matrix.toBlocks_fromBlocks₂₁] at h
  have hh := congrArg (fun T => Q * T) h
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hQD,
    Matrix.one_mul] at hh
  simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hh

/-- The diagonal block of the full inverse is a right inverse of the minor
Schur complement. -/
theorem schur_complement_mul_inverse_block (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R)
    (hLG : Matrix.fromBlocks A B C D * G = 1) (hQD : Q * D = 1) :
    (A - B * Q * C) * G.toBlocks₁₁ = 1 := by
  have h := congrArg Matrix.toBlocks₁₁ hLG
  rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at h
  simp only [Matrix.toBlocks_fromBlocks₁₁] at h
  rw [inverse_lower_block_eq A B C D Q G hLG hQD] at h
  simpa only [Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul] using h

/-- The companion upper-block elimination identity. -/
theorem inverse_upper_block_eq (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R)
    (hGL : G * Matrix.fromBlocks A B C D = 1) (hDQ : D * Q = 1) :
    G.toBlocks₁₂ = -(G.toBlocks₁₁ * B * Q) := by
  have h := congrArg Matrix.toBlocks₁₂ hGL
  rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at h
  simp only [Matrix.toBlocks_fromBlocks₁₂] at h
  have hh := congrArg (fun T => T * Q) h
  simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hDQ,
    Matrix.mul_one] at hh
  simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_right hh

/-- Both inverse identities for the minor Schur complement are consequences of
actual full and minor inverse equations. -/
theorem inverse_block_mul_schur_complement (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D Q : Matrix n n R)
    (G : Matrix (m ⊕ n) (m ⊕ n) R)
    (hGL : G * Matrix.fromBlocks A B C D = 1) (hDQ : D * Q = 1) :
    G.toBlocks₁₁ * (A - B * Q * C) = 1 := by
  have h := congrArg Matrix.toBlocks₁₁ hGL
  rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at h
  simp only [Matrix.toBlocks_fromBlocks₁₁] at h
  rw [inverse_upper_block_eq A B C D Q G hGL hDQ] at h
  simpa only [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, Matrix.mul_add, Matrix.mul_neg] using h
end BlockRing

/-- Put an arbitrary physical index first, with the remaining entries in their
usual increasing order. -/
def splitPhysicalIndex {N : ℕ} (i : Fin (N + 1)) : Unit ⊕ Fin N ≃ Fin (N + 1) where
  toFun := Sum.elim (fun _ => i) i.succAbove
  invFun := Fin.insertNth i (Sum.inl ()) Sum.inr
  left_inv := by
    intro x
    cases x with
    | inl a => cases a; simp
    | inr j => simp
  right_inv := by
    intro j
    refine i.succAboveCases ?_ (fun j => ?_) j <;> simp

@[simp] theorem splitPhysicalIndex_inl {N : ℕ} (i : Fin (N + 1)) :
    splitPhysicalIndex i (Sum.inl ()) = i := rfl
@[simp] theorem splitPhysicalIndex_inr {N : ℕ} (i : Fin (N + 1)) (j : Fin N) :
    splitPhysicalIndex i (Sum.inr j) = i.succAbove j := rfl

section MinorRing
variable {R : Type*} [Ring R] {N : ℕ}

/-- Delete one physical index from a block matrix. -/
def physicalMinor (A : Matrix (Fin (N+1)) (Fin (N+1)) R) (i : Fin (N+1)) :
    Matrix (Fin N) (Fin N) R := A.submatrix i.succAbove i.succAbove

/-- The actual row--minor--column contraction in the Schur equation. -/
def minorQuadraticForm (A : Matrix (Fin (N+1)) (Fin (N+1)) R)
    (Q : Matrix (Fin N) (Fin N) R) (i : Fin (N+1)) : R :=
  ∑ j, ∑ l, A i (i.succAbove j) * Q j l * A (i.succAbove l) i

/-- Self-consistency at an arbitrary physical index, derived from full and
minor inverse identities over the noncommutative internal block ring. -/
theorem minor_schur_mul_diagonal (A G : Matrix (Fin (N+1)) (Fin (N+1)) R)
    (Q : Matrix (Fin N) (Fin N) R) (i : Fin (N+1))
    (hAG : A * G = 1) (hQA : Q * physicalMinor A i = 1) :
    (A i i - minorQuadraticForm A Q i) * G i i = 1 := by
  let e := splitPhysicalIndex i
  let a : Matrix Unit Unit R := fun _ _ => A i i
  let b : Matrix Unit (Fin N) R := fun _ j => A i (i.succAbove j)
  let c : Matrix (Fin N) Unit R := fun j _ => A (i.succAbove j) i
  have hsplit : Matrix.fromBlocks a b c (physicalMinor A i) = A.submatrix e e := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> rfl
  have hag : Matrix.fromBlocks a b c (physicalMinor A i) * G.submatrix e e = 1 := by
    rw [hsplit, Matrix.submatrix_mul_equiv A G e e e, hAG, Matrix.submatrix_one_equiv]
  have hh := schur_complement_mul_inverse_block a b c (physicalMinor A i) Q
    (G.submatrix e e) hag hQA
  have he := congrArg (fun T : Matrix Unit Unit R => T () ()) hh
  simp [a, b, c, e, Matrix.mul_apply, Matrix.toBlocks₁₁,
    Matrix.submatrix_apply, Finset.sum_mul] at he
  rw [Finset.sum_comm] at he
  exact he

/-- Companion left-inverse Schur equation. -/
theorem diagonal_mul_minor_schur (A G : Matrix (Fin (N+1)) (Fin (N+1)) R)
    (Q : Matrix (Fin N) (Fin N) R) (i : Fin (N+1))
    (hGA : G * A = 1) (hAQ : physicalMinor A i * Q = 1) :
    G i i * (A i i - minorQuadraticForm A Q i) = 1 := by
  let e := splitPhysicalIndex i
  let a : Matrix Unit Unit R := fun _ _ => A i i
  let b : Matrix Unit (Fin N) R := fun _ j => A i (i.succAbove j)
  let c : Matrix (Fin N) Unit R := fun j _ => A (i.succAbove j) i
  have hsplit : Matrix.fromBlocks a b c (physicalMinor A i) = A.submatrix e e := by
    apply Matrix.ext
    intro x y
    cases x <;> cases y <;> rfl
  have hga : G.submatrix e e * Matrix.fromBlocks a b c (physicalMinor A i) = 1 := by
    rw [hsplit, Matrix.submatrix_mul_equiv G A e e e, hGA, Matrix.submatrix_one_equiv]
  have hh := inverse_block_mul_schur_complement a b c (physicalMinor A i) Q
    (G.submatrix e e) hga hAQ
  have he := congrArg (fun T : Matrix Unit Unit R => T () ()) hh
  simp [a, b, c, e, Matrix.mul_apply, Matrix.toBlocks₁₁,
    Matrix.submatrix_apply, Finset.sum_mul] at he
  rw [Finset.sum_comm] at he
  exact he
theorem minorQuadraticForm_diagonal_sub (C : R)
    (H : Matrix (Fin (N+1)) (Fin (N+1)) R) (Q : Matrix (Fin N) (Fin N) R)
    (i : Fin (N+1)) :
    minorQuadraticForm (physicalLift C - H) Q i = minorQuadraticForm H Q i := by
  simp only [minorQuadraticForm, Matrix.sub_apply, physicalLift, Matrix.diagonal_apply,
    Fin.ne_succAbove, Fin.succAbove_ne, if_false, zero_sub, neg_mul, mul_neg, neg_neg]
end MinorRing

section ActualPencil
variable {k d N : ℕ} (L : Pencil k d)

/-- Delete a physical row and column from every original input matrix. -/
def inputMinor (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (i : Fin (N+1)) : Fin k → Matrix (Fin N) (Fin N) ℂ :=
  fun r => physicalMinor (X r) i

theorem inputMinor_hermitian
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1))
    (hX : ∀ r, (X r).conjTranspose = X r) :
    ∀ r, (inputMinor X i r).conjTranspose = inputMinor X i r := by
  intro r
  simp only [inputMinor, physicalMinor, Matrix.conjTranspose_submatrix, hX]

/-- Taking a physical principal minor commutes with evaluation of the fixed
linear pencil. Thus the minor inverse is again an actual generalized resolvent. -/
theorem Pencil.physicalMinor_evaluate (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) :
    physicalMinor (physicalLift (L.constant z) - L.physicalRandomPart X) i =
      physicalLift (L.constant z) - L.physicalRandomPart (inputMinor X i) := by
  ext j l a b
  simp [physicalMinor, physicalLift, Matrix.diagonal_apply, Pencil.physicalRandomPart,
    inputMinor, Fin.succAbove_right_inj]

/-- The companion physical inverse identity on the other side. -/
theorem Pencil.physicalBlock_resolvent_identity_right {n : ℕ} (z : ℂ)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) (h : IsUnit (L.evaluate z X)) :
    L.physicalResolvent z X *
      (physicalLift (L.constant z) - L.physicalRandomPart X) = 1 := by
  rw [Pencil.physicalResolvent, ← L.physicalBlocks_evaluate]
  rw [← map_mul, ← map_one (physicalBlocks (m := Fin (d+1)) (n := Fin n))]
  congr 1
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact Ring.inverse_mul_cancel _ h

/-- The row contraction which fluctuates around the self-energy in the
leave-one-out Dyson equation. It uses the inverse of the actual input minor. -/
def Pencil.minorSelfEnergy (z : ℂ)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (i : Fin (N+1)) :
    InternalMatrix d :=
  minorQuadraticForm (L.physicalRandomPart X)
    (L.physicalResolvent z (inputMinor X i)) i

/-- Actual matrix-pencil Schur self-consistency. All full and minor
invertibility is obtained from the polynomial realization at off-real z. -/
theorem Pencil.actual_minor_schur_equation {p : NCPolynomial k} (hL : L.Realizes p)
    (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (N+1)) :
    (L.constant z - L.physicalRandomPart X i i - L.minorSelfEnergy z X i) *
      L.physicalResolvent z X i i = 1 := by
  have hA : IsUnit (L.evaluate z X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hL _ X z hX hz).1)
  have hQ : IsUnit (L.evaluate z (inputMinor X i)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hL _ _ z (inputMinor_hermitian X i hX) hz).1)
  have hm := L.physicalBlock_resolvent_identity_right z (inputMinor X i) hQ
  rw [← L.physicalMinor_evaluate z X i] at hm
  have hs := minor_schur_mul_diagonal
    (physicalLift (L.constant z) - L.physicalRandomPart X)
    (L.physicalResolvent z X) (L.physicalResolvent z (inputMinor X i)) i
    (L.physicalBlock_resolvent_identity z X hA) hm
  rw [minorQuadraticForm_diagonal_sub] at hs
  simpa only [Matrix.sub_apply, physicalLift, Matrix.diagonal_apply_eq] using hs

end ActualPencil
end PolynomialWigner
