import PolynomialWigner.Covariance
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-!
# Cutting traces at physical entry directions

Physical coordinates are the outer matrix indices and internal matrices
are allowed as coefficients. The trace-cut formula is proved for any number
of coordinate insertions, including noncommuting internal coefficients.
-/

noncomputable section

namespace PolynomialWigner

open scoped BigOperators

section ExactCuts

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- One intervening matrix, followed by one supported entry direction. -/
abbrev CutSegment (n R : Type*) := Matrix n n R × n × n × R

/-- The actual matrix product after the first entry direction. -/
def directionTail : List (CutSegment n R) → Matrix n n R
  | [] => 1
  | (B, i, j, K) :: l => B * Matrix.stdBasisMatrix i j K * directionTail l

/-- The internal product obtained by cutting at each entry direction. -/
def cutScalar (i j : n) (K : R) (C : Matrix n n R) : List (CutSegment n R) → R
  | [] => K * C j i
  | (B, u, v, A) :: l => cutScalar i v (K * B j u * A) C l

/-- Exact trace cutting, for arbitrarily many directions and arbitrary
noncommuting internal blocks. In particular every intervening matrix is
evaluated at two physical sites selected by the direction matrices. -/
theorem trace_direction_chain (i j : n) (K : R) (C : Matrix n n R)
    (l : List (CutSegment n R)) :
    Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C) =
      cutScalar i j K C l := by
  induction l generalizing j K with
  | nil => simp [directionTail, cutScalar, trace_coordinate_mul]
  | cons s l ih =>
    rcases s with ⟨B, u, v, A⟩
    simp only [directionTail, cutScalar]
    rw [← mul_assoc, ← mul_assoc,
      Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix]
    exact ih v (K * B j u * A)

/-- The one-direction cut used for the first derivative in Lemma 3.10. -/
theorem trace_one_direction_cut (K : R) (B : Matrix n n R) (i j : n) :
    Matrix.trace (Matrix.stdBasisMatrix i j K * B) = K * B j i :=
  trace_coordinate_mul K B i j

/-- Two cuts produce two blocks with fixed endpoints, with no sum over
the physical dimension. -/
theorem trace_two_direction_cut (K A : R) (B C : Matrix n n R) (i j u v : n) :
    Matrix.trace (Matrix.stdBasisMatrix i j K * B *
      Matrix.stdBasisMatrix u v A * C) = K * B j u * A * C v i := by
  rw [Matrix.StdBasisMatrix.stdBasisMatrix_mul_mul_stdBasisMatrix,
    trace_coordinate_mul]

end ExactCuts

section CutBounds

variable {n R : Type*} [Fintype n] [DecidableEq n] [NormedRing R]

/-- Product of the norms of the selected blocks and internal coefficients.
It contains no factor depending on the physical dimension. -/
def cutNorm (i j : n) (K : ℝ) (C : Matrix n n R) : List (CutSegment n R) → ℝ
  | [] => K * ‖C j i‖
  | (B, u, v, A) :: l => cutNorm i v (K * ‖B j u‖ * ‖A‖) C l

omit [Fintype n] [DecidableEq n] in
theorem cutNorm_mono (i j : n) (a b : ℝ) (hab : a ≤ b)
    (C : Matrix n n R) (l : List (CutSegment n R)) :
    cutNorm i j a C l ≤ cutNorm i j b C l := by
  induction l generalizing j a b with
  | nil => exact mul_le_mul_of_nonneg_right hab (norm_nonneg _)
  | cons s l ih =>
    rcases s with ⟨B, u, v, A⟩
    exact ih v _ _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) (norm_nonneg _))

/-- A trace with any number of coordinate cuts is bounded by the product
of the corresponding block norms. This is the dimension-independent
algebraic input to the maximum bounds in (3.43). -/
theorem norm_trace_direction_chain_le (i j : n) (K : R) (C : Matrix n n R)
    (l : List (CutSegment n R)) :
    ‖Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C)‖ ≤
      cutNorm i j ‖K‖ C l := by
  rw [trace_direction_chain]
  induction l generalizing j K with
  | nil => exact norm_mul_le _ _
  | cons s l ih =>
    rcases s with ⟨B, u, v, A⟩
    exact (ih v (K * B j u * A)).trans
      (cutNorm_mono i v _ _ ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) C l)

omit [Fintype n] [DecidableEq n] in
/-- If all intervening blocks are bounded single resolvents, only the
terminal regular block contributes its long-resolvent factor. The power
of that factor is independent of the number of inserted directions. -/
theorem cutNorm_le_uniform_single_blocks (i j : n) (a M Y : ℝ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (C : Matrix n n R) (l : List (CutSegment n R))
    (hC : ∀ u v, ‖C u v‖ ≤ Y)
    (hl : ∀ s ∈ l, ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M) :
    cutNorm i j a C l ≤ a * M ^ (2 * l.length) * Y := by
  induction l generalizing j a with
  | nil =>
    simpa [cutNorm] using mul_le_mul_of_nonneg_left (hC j i) ha
  | cons s l ih =>
    rcases s with ⟨B, u, v, A⟩
    have hs := hl (B, u, v, A) (List.mem_cons_self)
    have ht : ∀ s ∈ l, ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M :=
      fun s h => hl s (List.mem_cons_of_mem _ h)
    have hc : a * ‖B j u‖ * ‖A‖ ≤ a * M * M := by
      apply mul_le_mul _ hs.1 (norm_nonneg _) (mul_nonneg ha hM)
      exact mul_le_mul_of_nonneg_left (hs.2 j u) ha
    calc
      _ ≤ (a * ‖B j u‖ * ‖A‖) * M ^ (2 * l.length) * Y :=
        ih v _ (by positivity) ht
      _ ≤ (a * M * M) * M ^ (2 * l.length) * Y := by gcongr
      _ = a * M ^ (2 * ((B, u, v, A) :: l).length) * Y := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, pow_add, pow_two]
        ring

/-- The maximum trace estimate with one regular block and arbitrarily
many extra entry derivatives. Unlike a crude operator norm estimate,
the bound contains only one long-block factor `Y`. -/
theorem norm_trace_one_regular_block_le (i j : n) (K : R) (C : Matrix n n R)
    (l : List (CutSegment n R)) (M Y : ℝ) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hC : ∀ u v, ‖C u v‖ ≤ Y)
    (hl : ∀ s ∈ l, ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M) :
    ‖Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C)‖ ≤
      ‖K‖ * M ^ (2 * l.length) * Y :=
  (norm_trace_direction_chain_le i j K C l).trans
    (cutNorm_le_uniform_single_blocks i j ‖K‖ M Y (norm_nonneg _) hM hY C l hC hl)

end CutBounds

section NormalizedCutBounds

variable {n R : Type*} [Fintype n] [DecidableEq n]
  [NormedRing R] [NormedAlgebra ℂ R]

/-- The normalized trace-cut bound with the exact scale `1/(Nη)`.
`Y` is the constant in the regular two-resolvent block estimate; increasing
the number of derivatives affects only the power of the bounded constant
`M`, never the exponent of `η`. The internal trace may be used for `φ`. -/
theorem norm_normalized_regular_trace_cut_le (φ : R →L[ℂ] ℂ)
    (N : ℕ) (η M Y : ℝ) (hη : 0 < η) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (i j : n) (K : R) (C : Matrix n n R) (l : List (CutSegment n R))
    (hC : ∀ u v, ‖C u v‖ ≤ Y / η)
    (hl : ∀ s ∈ l, ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M) :
    ‖(N : ℂ)⁻¹ * φ (Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C))‖ ≤
      (‖φ‖ * ‖K‖ * M ^ (2 * l.length) * Y) / ((N : ℝ) * η) := by
  have hc := norm_trace_one_regular_block_le i j K C l M (Y / η) hM
    (div_nonneg hY hη.le) hC hl
  have hφ := φ.le_opNorm (Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * (‖φ‖ * (‖K‖ * M ^ (2 * l.length) * (Y / η))) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact hφ.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- The corresponding `1/(Nη²)` cut estimate for a three-resolvent
regular block. Its spectral exponent is again independent of the number
of extra bounded single-resolvent pieces. -/
theorem norm_normalized_three_resolvent_cut_le (φ : R →L[ℂ] ℂ)
    (N : ℕ) (η M Y : ℝ) (hη : 0 < η) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (i j : n) (K : R) (C : Matrix n n R) (l : List (CutSegment n R))
    (hC : ∀ u v, ‖C u v‖ ≤ Y / η ^ 2)
    (hl : ∀ s ∈ l, ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M) :
    ‖(N : ℂ)⁻¹ * φ (Matrix.trace (Matrix.stdBasisMatrix i j K * directionTail l * C))‖ ≤
      (‖φ‖ * ‖K‖ * M ^ (2 * l.length) * Y) / ((N : ℝ) * η ^ 2) :=
  norm_normalized_regular_trace_cut_le φ N (η ^ 2) M Y (sq_pos_of_pos hη) hM hY
    i j K C l hC hl

/-- Expanding real/imaginary directions and repeated product rules gives
a finite sum of cut traces. Summing their proved bounds affects only
the explicit finite constant, preserving the scale `1/(Nη)`. -/
theorem norm_sum_normalized_regular_cuts_le {ι : Type*} [Fintype ι]
    (φ : R →L[ℂ] ℂ) (N : ℕ) (η M Y : ℝ)
    (hη : 0 < η) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (i j : ι → n) (K : ι → R) (C : ι → Matrix n n R)
    (l : ι → List (CutSegment n R)) (c : ι → ℂ)
    (hC : ∀ t u v, ‖C t u v‖ ≤ Y / η)
    (hl : ∀ t s, s ∈ l t → ‖s.2.2.2‖ ≤ M ∧ ∀ u v, ‖s.1 u v‖ ≤ M) :
    ‖(N : ℂ)⁻¹ * ∑ t, c t *
      φ (Matrix.trace (Matrix.stdBasisMatrix (i t) (j t) (K t) * directionTail (l t) * C t))‖ ≤
      (‖φ‖ * (∑ t, ‖c t‖ * ‖K t‖ * M ^ (2 * (l t).length)) * Y) /
        ((N : ℝ) * η) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ t, ‖(N : ℂ)⁻¹ * (c t *
        φ (Matrix.trace (Matrix.stdBasisMatrix (i t) (j t) (K t) * directionTail (l t) * C t)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ *
        ((‖φ‖ * ‖K t‖ * M ^ (2 * (l t).length) * Y) / ((N : ℝ) * η)) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_normalized_regular_trace_cut_le φ N η M Y hη hM hY
          (i t) (j t) (K t) (C t) (l t) (hC t) (hl t)) (norm_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      ring

end NormalizedCutBounds

section TwoSiteParity

/-- An odd number of off-diagonal direction matrices in a closed two-site
trace forces an off-diagonal intervening block. Here `s k` is the source
site of direction `k`, `!s k` its target, and the last source is identified
with the initial one. This is the parity argument in (3.49)--(3.50). -/
theorem odd_two_site_closed_chain_has_off_diagonal (m : ℕ) (hm : Odd m)
    (s : ℕ → Bool) (hclosed : s m = s 0) :
    ∃ k < m, (!s k) ≠ s (k + 1) := by
  by_contra h
  have hstep : ∀ k < m, s (k + 1) = !s k := by
    intro k hk
    by_contra hh
    exact h ⟨k, hk, Ne.symm hh⟩
  have hpath : ∀ k ≤ m, s k = (Bool.not^[k]) (s 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep k (Nat.lt_of_succ_le hk),
        ih (Nat.le_trans (Nat.le_succ k) hk), Function.iterate_succ_apply']
  have hflip : (Bool.not^[m]) = Bool.not :=
    Function.Involutive.iterate_odd Bool.not_not hm
  have hbad := hpath m le_rfl
  rw [hclosed, hflip] at hbad
  cases hs : s 0 <;> simp [hs] at hbad

end TwoSiteParity

section SquareSums

variable {n E : Type*} [Fintype n] [NormedAddCommGroup E]

/-- Squared block norm, with no choice of matrix norm implicit. -/
def physicalBlockEnergy (Y : Matrix n n E) : ℝ := ∑ i, ∑ j, ‖Y i j‖ ^ 2

/-- Summing only selected off-diagonal blocks never exceeds the full
Hilbert--Schmidt square. -/
theorem selected_block_square_sum_le (Y : Matrix n n E) (p : n → n → Prop)
    [DecidableRel p] :
    (∑ i, ∑ j, if p i j then ‖Y i j‖ ^ 2 else 0) ≤ physicalBlockEnergy Y := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  split_ifs
  · exact le_rfl
  · positivity

theorem diagonal_block_square_sum_le (Y : Matrix n n E) :
    (∑ i, ‖Y i i‖ ^ 2) ≤ physicalBlockEnergy Y := by
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖Y i j‖) (Finset.mem_univ i)

/-- Repeating a diagonal block while a second site varies costs precisely
one factor of the physical dimension, as in (3.44). -/
theorem repeated_diagonal_block_square_sum_le (Y : Matrix n n E) :
    (∑ i, ∑ _j : n, ‖Y i i‖ ^ 2) ≤
      (Fintype.card n : ℝ) * physicalBlockEnergy Y := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (diagonal_block_square_sum_le Y) (Nat.cast_nonneg _)

/-- The two possible repeated diagonal endpoints satisfy the same square
sum bound, with the explicit fixed constant four. -/
theorem two_endpoint_diagonal_square_sum_le (Y : Matrix n n E) :
    (∑ i, ∑ j, (‖Y i i‖ + ‖Y j j‖) ^ 2) ≤
      4 * (Fintype.card n : ℝ) * physicalBlockEnergy Y := by
  have hp : ∀ i j, (‖Y i i‖ + ‖Y j j‖) ^ 2 ≤
      2 * (‖Y i i‖ ^ 2 + ‖Y j j‖ ^ 2) := by
    intro i j
    nlinarith [sq_nonneg (‖Y i i‖ - ‖Y j j‖)]
  calc
    _ ≤ ∑ i, ∑ j, 2 * (‖Y i i‖ ^ 2 + ‖Y j j‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hp i j))
    _ = 4 * ((Fintype.card n : ℝ) * ∑ i, ‖Y i i‖ ^ 2) := by
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hd := mul_le_mul_of_nonneg_left (diagonal_block_square_sum_le Y)
        (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
      nlinarith

end SquareSums

section NormalizedSquareSums

variable {n R : Type*} [Fintype n] [DecidableEq n]
  [NormedRing R] [NormedAlgebra ℂ R]

/-- A single cut, including the internal trace, has the exact squared
normalization `N⁻²`. -/
theorem normalized_coordinate_trace_sq_le (φ : R →L[ℂ] ℂ) (K : R)
    (Y : Matrix n n R) (N : ℕ) (i j : n) :
    ‖(N : ℂ)⁻¹ * φ (Matrix.trace (Matrix.stdBasisMatrix i j K * Y))‖ ^ 2 ≤
      ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 * ‖Y j i‖ ^ 2 := by
  rw [trace_coordinate_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ‖φ (K * Y j i)‖ ≤ (‖φ‖ * ‖K‖) * ‖Y j i‖ := by
    apply (φ.le_opNorm _).trans
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_mul_le K (Y j i)) (norm_nonneg φ)
  have hb := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hs := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (norm_nonneg _)) hb 2
  simpa only [mul_pow, mul_assoc] using hs

/-- Summing the first, off-diagonal cut requires no repeated-site factor.
This is the Hilbert--Schmidt square-sum improvement in the first line of
(3.44) before inserting the regular two-resolvent estimate. -/
theorem normalized_coordinate_trace_square_sum_le (φ : R →L[ℂ] ℂ) (K : R)
    (Y : Matrix n n R) (N : ℕ) :
    (∑ i, ∑ j, ‖(N : ℂ)⁻¹ *
      φ (Matrix.trace (Matrix.stdBasisMatrix i j K * Y))‖ ^ 2) ≤
      ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 * physicalBlockEnergy Y := by
  calc
    _ ≤ ∑ i, ∑ j, ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 * ‖Y j i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
        (fun j _ => normalized_coordinate_trace_sq_le φ K Y N i j))
    _ = _ := by
      simp only [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

/-- When a diagonal block is repeated while the other site varies, the
same argument costs exactly one factor of `card n`. -/
theorem normalized_repeated_diagonal_trace_square_sum_le (φ : R →L[ℂ] ℂ) (K : R)
    (Y : Matrix n n R) (N : ℕ) :
    (∑ i, ∑ _j : n, ‖(N : ℂ)⁻¹ *
      φ (Matrix.trace (Matrix.stdBasisMatrix i i K * Y))‖ ^ 2) ≤
      ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 *
        ((Fintype.card n : ℝ) * physicalBlockEnergy Y) := by
  calc
    _ ≤ ∑ i, ∑ _j : n, ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 * ‖Y i i‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
        (fun _ _ => normalized_coordinate_trace_sq_le φ K Y N i i))
    _ = ((N : ℝ)⁻¹ * (‖φ‖ * ‖K‖)) ^ 2 * (∑ i, ∑ _j : n, ‖Y i i‖ ^ 2) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (repeated_diagonal_block_square_sum_le Y) (sq_nonneg _)

end NormalizedSquareSums

section PhysicalSupport

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

/-- Projection onto a fixed set of physical sites, retaining the entire
internal coefficient at each such site. -/
def physicalProjection (s : Finset n) : Matrix n n R :=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

theorem physicalProjection_idempotent (s : Finset n) :
    (physicalProjection (R := R) s : Matrix n n R) * physicalProjection (R := R) s = physicalProjection (R := R) s := by
  ext i j
  simp [physicalProjection, Matrix.diagonal_mul, Matrix.diagonal_apply]
  split_ifs <;> simp_all

theorem physicalProjection_mul_apply (s : Finset n) (A : Matrix n n R) (i j : n) :
    (physicalProjection (R := R) s * A) i j = if i ∈ s then A i j else 0 := by
  simp [physicalProjection, Matrix.diagonal_mul, ite_mul]

theorem mul_physicalProjection_apply (s : Finset n) (A : Matrix n n R) (i j : n) :
    (A * physicalProjection (R := R) s) i j = if j ∈ s then A i j else 0 := by
  simp [physicalProjection, Matrix.mul_diagonal, mul_ite]

/-- A coordinate direction is supported on its source and target sites. -/
theorem coordinate_supported (s : Finset n) (i j : n) (K : R)
    (hi : i ∈ s) (hj : j ∈ s) :
    physicalProjection (R := R) s * Matrix.stdBasisMatrix i j K = Matrix.stdBasisMatrix i j K ∧
      Matrix.stdBasisMatrix i j K * physicalProjection (R := R) s = Matrix.stdBasisMatrix i j K := by
  constructor
  · ext a b
    rw [physicalProjection_mul_apply]
    by_cases ha : a ∈ s
    · simp [ha]
    · have hia : i ≠ a := by intro he; subst a; contradiction
      simp [ha, Matrix.stdBasisMatrix, hia]
  · ext a b
    rw [mul_physicalProjection_apply]
    by_cases hb : b ∈ s
    · simp [hb]
    · have hjb : j ≠ b := by intro he; subst b; contradiction
      simp [hb, Matrix.stdBasisMatrix, hjb]

/-- Both terms of a real off-diagonal Wigner coordinate lie on two sites. -/
theorem real_coordinate_two_site_support (K : R) (i j : n) :
    physicalProjection (R := R) {i, j} * realCoordinate K i j = realCoordinate K i j ∧
      realCoordinate K i j * physicalProjection (R := R) {i, j} = realCoordinate K i j := by
  have h₁ := coordinate_supported ({i, j} : Finset n) i j K (by simp) (by simp)
  have h₂ := coordinate_supported ({i, j} : Finset n) j i K (by simp) (by simp)
  simp only [realCoordinate, mul_add, add_mul, h₁.1, h₁.2, h₂.1, h₂.2, and_self]

variable [Algebra ℂ R]

/-- The imaginary coordinate in the complex case has the same support;
the signs and factors of `i` do not affect the two-site argument. -/
theorem imaginary_coordinate_two_site_support (K : R) (i j : n) :
    physicalProjection (R := R) {i, j} * imaginaryCoordinate K i j = imaginaryCoordinate K i j ∧
      imaginaryCoordinate K i j * physicalProjection (R := R) {i, j} = imaginaryCoordinate K i j := by
  have h₁ := coordinate_supported ({i, j} : Finset n) i j K (by simp) (by simp)
  have h₂ := coordinate_supported ({i, j} : Finset n) j i K (by simp) (by simp)
  simp only [imaginaryCoordinate, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    h₁.1, h₁.2, h₂.1, h₂.2, and_self]

omit [Algebra ℂ R] in
/-- The supported Woodbury correction involves only the fixed set of
physical sites; no ambient-dimensional sum remains. -/
theorem supported_correction_entry (s : Finset n) (G W : Matrix n n R) (i j : n) :
    ((G * physicalProjection (R := R) s) * W * (physicalProjection (R := R) s * G)) i j =
      ∑ k ∈ s, ∑ l ∈ s, G i k * W k l * G l j := by
  have hm : ∀ a b, (G * physicalProjection (R := R) s * W) a b =
      ∑ k, (if k ∈ s then G a k else 0) * W k b := by
    intro a b
    rw [Matrix.mul_apply]
    simp only [mul_physicalProjection_apply]
  rw [Matrix.mul_apply]
  simp_rw [hm, physicalProjection_mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_mem, Finset.univ_inter]

end PhysicalSupport

section SupportedEntryBound

variable {n R : Type*} [Fintype n] [DecidableEq n] [NormedRing R]

/-- Uniform entry stability under a supported Woodbury correction. For a
two-site perturbation the cardinal factor is at most four, independently
of the ambient dimension. -/
theorem norm_supported_correction_entry_le (s : Finset n) (G W : Matrix n n R)
    (i j : n) (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hrow : ∀ k ∈ s, ‖G i k‖ ≤ C) (hcol : ∀ l ∈ s, ‖G l j‖ ≤ C)
    (hW : ∀ k ∈ s, ∀ l ∈ s, ‖W k l‖ ≤ a) :
    ‖((G * physicalProjection (R := R) s) * W * (physicalProjection (R := R) s * G)) i j‖ ≤
      (s.card : ℝ) ^ 2 * C ^ 2 * a := by
  rw [supported_correction_entry]
  calc
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, ‖G i k * W k l * G l j‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun k hk => norm_sum_le _ _)
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, C * a * C := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      apply (norm_mul_le _ _).trans
      apply mul_le_mul _ (hcol l hl) (norm_nonneg _) (mul_nonneg hC ha)
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hrow k hk) (hW k hk l hl) (norm_nonneg _) hC)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end SupportedEntryBound

section ThirdCumulantParityCut

variable {d R : Type*} [NormedRing R]

/-- Label the two physical sites by a Boolean. -/
def twoSite (i j : d) (b : Bool) : d := if b then j else i

/-- The three-switch trace has either an off-diagonal regular block, or
an off-diagonal single-resolvent block. This bound evaluates all eight
orientations and retains precisely the gains needed for third cumulants. -/
theorem three_switch_block_norm_bound (Y G H : Matrix d d R)
    (i j : d) (hij : i ≠ j) (b₀ b₁ b₂ : Bool) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hG : ∀ u v, ‖G u v‖ ≤ M) (hH : ∀ u v, ‖H u v‖ ≤ M)
    (hGo : ∀ u v, u ≠ v → ‖G u v‖ ≤ δ)
    (hHo : ∀ u v, u ≠ v → ‖H u v‖ ≤ δ) :
    ‖Y (twoSite i j (!b₀)) (twoSite i j b₁)‖ *
      ‖G (twoSite i j (!b₁)) (twoSite i j b₂)‖ *
      ‖H (twoSite i j (!b₂)) (twoSite i j b₀)‖ ≤
      M ^ 2 * (‖Y i j‖ + ‖Y j i‖) + M * δ * (‖Y i i‖ + ‖Y j j‖) := by
  let O := ‖Y i j‖ + ‖Y j i‖
  let D := ‖Y i i‖ + ‖Y j j‖
  have hO : 0 ≤ O := by dsimp [O]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have off (y g h : ℝ) (hy : 0 ≤ y) (hg : 0 ≤ g) (hh : 0 ≤ h)
      (hyO : y ≤ O) (hgM : g ≤ M) (hhM : h ≤ M) :
      y * g * h ≤ M ^ 2 * O + M * δ * D := by
    have hb := mul_le_mul (mul_le_mul hyO hgM hg hO) hhM hh (mul_nonneg hO hM)
    nlinarith [mul_nonneg (mul_nonneg hM hδ) hD]
  have diag₁ (y g h : ℝ) (hy : 0 ≤ y) (hg : 0 ≤ g) (hh : 0 ≤ h)
      (hyD : y ≤ D) (hgδ : g ≤ δ) (hhM : h ≤ M) :
      y * g * h ≤ M ^ 2 * O + M * δ * D := by
    have hb := mul_le_mul (mul_le_mul hyD hgδ hg hD) hhM hh (mul_nonneg hD hδ)
    nlinarith [mul_nonneg (sq_nonneg M) hO]
  have diag₂ (y g h : ℝ) (hy : 0 ≤ y) (hg : 0 ≤ g) (hh : 0 ≤ h)
      (hyD : y ≤ D) (hgM : g ≤ M) (hhδ : h ≤ δ) :
      y * g * h ≤ M ^ 2 * O + M * δ * D := by
    have hb := mul_le_mul (mul_le_mul hyD hgM hg hD) hhδ hh (mul_nonneg hD hM)
    nlinarith [mul_nonneg (sq_nonneg M) hO]
  have hYij : ‖Y i j‖ ≤ O := le_add_of_nonneg_right (norm_nonneg _)
  have hYji : ‖Y j i‖ ≤ O := le_add_of_nonneg_left (norm_nonneg _)
  have hYii : ‖Y i i‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have hYjj : ‖Y j j‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  change _ ≤ M ^ 2 * O + M * δ * D
  cases b₀ <;> cases b₁ <;> cases b₂ <;> simp only [twoSite, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  · exact off _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYji (hG _ _) (hH _ _)
  · exact off _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYji (hG _ _) (hH _ _)
  · exact diag₂ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYjj (hG _ _) (hHo _ _ hij.symm)
  · exact diag₁ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYjj (hGo _ _ hij) (hH _ _)
  · exact diag₁ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYii (hGo _ _ hij.symm) (hH _ _)
  · exact diag₂ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYii (hG _ _) (hHo _ _ hij)
  · exact off _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYij (hG _ _) (hH _ _)
  · exact off _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hYij (hG _ _) (hH _ _)

end ThirdCumulantParityCut

end PolynomialWigner
