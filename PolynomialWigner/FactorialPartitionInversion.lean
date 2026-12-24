import PolynomialWigner.FactorialPartitionFibers

/-! Integer Möbius cancellation for set partitions, proved by inserting the final label. -/
noncomputable section
open scoped BigOperators Classical

namespace PolynomialWigner.FactorialPartition
variable {n : ℕ}

/-- The signed sum over partitions constant on a label assignment. -/
def compatibleCoefficientSum {α : Type*} (t : Fin n → α) : ℤ :=
  ∑ p : FactorialPartition n, if p.Compatible t then p.coefficient else 0

theorem sum_coefficient_extend {α : Type*} (p : FactorialPartition n)
    (t : Fin n → α) (a : α) :
    (∑ r : Option p.Roots, if (p.extend r).Compatible (Fin.snoc t a)
      then (p.extend r).coefficient else 0) =
      (if p.Compatible t then p.coefficient else 0) *
        (1 - ∑ i : Fin n, if t i = a then (1 : ℤ) else 0) := by
  classical
  rw [Fintype.sum_option]
  simp only [compatible_extend_none,compatible_extend_some,
    coefficient_extend_none,coefficient_extend_some]
  by_cases ht : p.Compatible t
  · simp only [ht,if_true,true_and]
    have he (r : p.Roots) :
        (if t r.val = a then -(p.blockSize r.val : ℤ) * p.coefficient else 0) =
        -(if t r.val = a then (p.blockSize r.val : ℤ) else 0) * p.coefficient := by
      split_ifs <;> simp
    simp_rw [he]
    rw [← Finset.sum_mul,Finset.sum_neg_distrib,p.weighted_fiber_identity t a ht]
    ring
  · simp [ht]

theorem compatibleCoefficientSum_snoc {α : Type*} (t : Fin n → α) (a : α) :
    compatibleCoefficientSum (Fin.snoc t a) = compatibleCoefficientSum t *
      (1 - ∑ i : Fin n, if t i = a then (1 : ℤ) else 0) := by
  classical
  unfold compatibleCoefficientSum
  rw [← extendEquiv.sum_comp]
  change (∑ pr : Σ p : FactorialPartition n, Option p.Roots,
    if (pr.1.extend pr.2).Compatible (Fin.snoc t a)
      then (pr.1.extend pr.2).coefficient else 0) = _
  rw [Fintype.sum_sigma]
  simp_rw [sum_coefficient_extend]
  exact (Finset.sum_mul ..).symm

private theorem injective_snoc_iff {α : Type*} (t : Fin n → α) (a : α) :
    Function.Injective (Fin.snoc t a) ↔ Function.Injective t ∧ a ∉ Set.range t := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i j hij
      have hh : (Fin.snoc t a : Fin (n+1) → α) i.castSucc = (Fin.snoc t a : Fin (n+1) → α) j.castSucc := by simpa using hij
      exact Fin.castSucc_injective n (h hh)
    · rintro ⟨i,hi⟩
      have hh : (Fin.snoc t a : Fin (n+1) → α) i.castSucc = (Fin.snoc t a : Fin (n+1) → α) (Fin.last n) := by simpa using hi
      exact Fin.castSucc_ne_last i (h hh)
  · rintro ⟨ht,ha⟩ i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i => ?_) i <;>
      refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro hh
      exact False.elim (ha ⟨j,by simpa using hh.symm⟩)
    · intro hh
      exact False.elim (ha ⟨i,by simpa using hh⟩)
    · intro hh
      exact congrArg Fin.castSucc (ht (by simpa using hh))

private theorem sum_eq_of_injective {α : Type*} (t : Fin n → α) (a : α)
    (ht : Function.Injective t) :
    (∑ i : Fin n, if t i = a then (1 : ℤ) else 0) =
      if a ∈ Set.range t then 1 else 0 := by
  classical
  by_cases ha : a ∈ Set.range t
  · obtain ⟨j,rfl⟩ := ha
    simp only [ht.eq_iff]
    simp
  · simp only [ha,if_false]
    exact Finset.sum_eq_zero fun i _ => if_neg (fun h => ha ⟨i,h⟩)

/-- The literal signed-factorial coefficients invert the equality constraints:
only injective label assignments survive. -/
theorem compatibleCoefficientSum_eq {α : Type*} (t : Fin n → α) :
    compatibleCoefficientSum t = if Function.Injective t then 1 else 0 := by
  classical
  induction n with
  | zero =>
    have ht : Function.Injective t := fun i => Fin.elim0 i
    simp [compatibleCoefficientSum,Compatible,coefficient,ht]
  | succ n ih =>
    let u : Fin n → α := fun i => t i.castSucc
    let a : α := t (Fin.last n)
    have he : Fin.snoc u a = t := Fin.snoc_init_self t
    rw [← he,compatibleCoefficientSum_snoc,ih]
    simp only [injective_snoc_iff]
    by_cases hu : Function.Injective u
    · rw [sum_eq_of_injective u a hu]
      by_cases ha : a ∈ Set.range u <;> simp [hu,ha]
    · simp [hu]

end PolynomialWigner.FactorialPartition
