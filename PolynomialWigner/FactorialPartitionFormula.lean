import PolynomialWigner.FactorialPartitionInversion

/-!
# Literal finite-label partition formula (4.58)

This is the sum over all set partitions, with the coefficient
`∏ B, (-1)^(|B|-1) (|B|-1)!`. It holds for arbitrary tests, in any
commutative ring, and does not require distinct particle locations.
-/
noncomputable section
open scoped BigOperators Classical

namespace PolynomialWigner
namespace FactorialPartition

variable {q : ℕ} {α R : Type*} [Fintype α] [CommRing R]

omit [Fintype α] in
theorem compatibleCoefficientSum_cast (t : Fin q → α) :
    (∑ p : FactorialPartition q, if p.Compatible t then (p.coefficient : R) else 0) =
      if Function.Injective t then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z : R)) (compatibleCoefficientSum_eq t)
  simpa only [compatibleCoefficientSum,Int.cast_sum,Int.cast_ite,Int.cast_one,
    Int.cast_zero] using h

/-- First, the partition sum imposes equality constraints on arbitrary label maps. -/
theorem sum_injective_eq_constrained_partitions (φ : (Fin q → α) → R) :
    (∑ t : Fin q → α, if Function.Injective t then φ t else 0) =
      ∑ p : FactorialPartition q, (p.coefficient : R) *
        ∑ t : Fin q → α, if p.Compatible t then φ t else 0 := by
  symm
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have he (p : FactorialPartition q) :
      (p.coefficient : R) * (if p.Compatible t then φ t else 0) =
        (if p.Compatible t then (p.coefficient : R) else 0) * φ t := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.sum_mul,compatibleCoefficientSum_cast]
  split_ifs <;> simp

/-- Constant-on-block assignments are exactly independent choices of a label for each block. -/
theorem constrained_sum_eq_block_assignments (p : FactorialPartition q)
    (φ : (Fin q → α) → R) :
    (∑ t : Fin q → α, if p.Compatible t then φ t else 0) =
      ∑ a : p.Roots → α, φ (fun j => a ⟨p.root j,p.root_root j⟩) := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := p.Compatible)
    (F := (inferInstance : Fintype {t : Fin q → α // p.Compatible t}))
    _ (by simp) φ]
  rw [← (p.compatibleAssignmentEquiv α).sum_comp]
  rfl

/-- Exact inclusion-exclusion on coinciding particle labels, for arbitrary tests. -/
theorem sum_injective_eq_partition_sum (φ : (Fin q → α) → R) :
    (∑ t : Fin q → α, if Function.Injective t then φ t else 0) =
      ∑ p : FactorialPartition q, (p.coefficient : R) *
        ∑ a : p.Roots → α, φ (fun j => a ⟨p.root j,p.root_root j⟩) := by
  rw [sum_injective_eq_constrained_partitions]
  simp_rw [constrained_sum_eq_block_assignments]

/-- The coefficient in a scalar ring is literally the product in (4.58). -/
theorem coefficient_cast_eq_prod_blocks (p : FactorialPartition q) :
    (p.coefficient : R) = ∏ r : p.Roots,
      (-1 : R)^((p.block r.val).card-1) * (((p.block r.val).card-1).factorial : R) := by
  rw [coefficient_eq_prod_roots]
  simp only [Int.cast_prod,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast]

/-- The displayed partition formula with the signed factorial coefficients expanded. -/
theorem sum_injective_eq_partition_sum_explicit (φ : (Fin q → α) → R) :
    (∑ t : Fin q → α, if Function.Injective t then φ t else 0) =
      ∑ p : FactorialPartition q,
        (∏ r : p.Roots, (-1 : R)^((p.block r.val).card-1) *
          (((p.block r.val).card-1).factorial : R)) *
        ∑ a : p.Roots → α, φ (fun j => a ⟨p.root j,p.root_root j⟩) := by
  rw [sum_injective_eq_partition_sum]
  simp_rw [coefficient_cast_eq_prod_blocks]

end FactorialPartition

/-- Formula (4.58) for finite real factorial statistics, including repeated particle locations. -/
theorem factorialStatistic_partition {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℝ) :
    factorialStatistic x φ = ∑ p : FactorialPartition q, (p.coefficient : ℝ) *
      ∑ a : p.Roots → Fin N, φ (fun j => x (a ⟨p.root j,p.root_root j⟩)) := by
  classical
  apply Eq.trans ?_ (FactorialPartition.sum_injective_eq_partition_sum
    (q := q) (α := Fin N) (fun t => φ (fun j => x (t j))))
  unfold factorialStatistic
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> rfl

/-- The same literal partition identity for complex factorial statistics. -/
theorem complexFactorialStatistic_partition {N q : ℕ} (x : Fin N → ℝ)
    (φ : (Fin q → ℝ) → ℂ) :
    complexFactorialStatistic x φ = ∑ p : FactorialPartition q, (p.coefficient : ℂ) *
      ∑ a : p.Roots → Fin N, φ (fun j => x (a ⟨p.root j,p.root_root j⟩)) := by
  classical
  apply Eq.trans ?_ (FactorialPartition.sum_injective_eq_partition_sum
    (q := q) (α := Fin N) (fun t => φ (fun j => x (t j))))
  unfold complexFactorialStatistic
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> rfl

end PolynomialWigner
