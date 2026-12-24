import PolynomialWigner.FactorialPartitions

/-! Fiber summation and assignments to the literal blocks of a canonical
finite partition.  No distinctness of particle positions is required. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FactorialPartition
variable {n : ℕ}

/-- Summing the fibers of the least-element map counts every label once. -/
 theorem sum_roots_sum_ite {M : Type*} [AddCommMonoid M]
    (p : FactorialPartition n) (h : Fin n → M) :
    (∑r:p.Roots,∑i:Fin n,if p.root i=r.val then h i else 0)=∑i:Fin n,h i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he (r:p.Roots) : p.root i=r.val ↔ r=⟨p.root i,p.root_root i⟩ := by
    constructor
    · intro hh; exact Subtype.ext hh.symm
    · intro hh; exact (congrArg Subtype.val hh).symm
  simp_rw [he]
  simp

/-- The actual finite blocks partition the full label set. -/
 theorem sum_roots_sum_block {M : Type*} [AddCommMonoid M]
    (p : FactorialPartition n) (h : Fin n → M) :
    (∑r:p.Roots,∑i∈p.block r.val,h i)=∑i:Fin n,h i := by
  classical
  simpa only [block,Finset.sum_filter] using p.sum_roots_sum_ite h

/-- The number of labels taking a specified value equals the weighted number
of blocks taking that value, for every block-compatible assignment. -/
 theorem weighted_fiber_identity {α : Type*} [DecidableEq α]
    (p : FactorialPartition n) (t : Fin n → α) (a : α)
    (ht : p.Compatible t) :
    (∑r:p.Roots,if t r.val=a then (p.blockSize r.val:ℤ) else 0)=
      ∑i:Fin n,if t i=a then (1:ℤ) else 0 := by
  classical
  have he (r:p.Roots) :
      (if t r.val=a then (p.blockSize r.val:ℤ) else 0)=
        ∑i:Fin n,if p.root i=r.val then (if t i=a then (1:ℤ) else 0) else 0 := by
    by_cases hr : t r.val=a
    · simp only [hr,ite_true,blockSize,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p.root i=r.val
      · have hti : t i=a := (ht i).symm.trans ((congrArg t hi).trans hr)
        simp [hi,hti]
      · simp [hi]
    · simp only [hr,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : p.root i=r.val
      · have hti : t i≠a := by
          intro h
          exact hr ((congrArg t hi).symm.trans ((ht i).trans h))
        simp [hi,hti]
      · simp [hi]
  simp_rw [he]
  exact p.sum_roots_sum_ite _

/-- Assignments of a value to every block are precisely assignments to labels
which are constant on every block. -/
 def compatibleAssignmentEquiv (p : FactorialPartition n) (α : Type*) :
    (p.Roots → α) ≃ {t : Fin n → α // p.Compatible t} where
  toFun a := ⟨fun i=>a ⟨p.root i,p.root_root i⟩,fun i=>by
    change a ⟨p.root (p.root i),p.root_root (p.root i)⟩=a ⟨p.root i,p.root_root i⟩
    exact congrArg a (Subtype.ext (p.root_root i))⟩
  invFun t r := t.val r.val
  left_inv a := by
    funext r
    change a ⟨p.root r.val,p.root_root r.val⟩=a r
    congr 1
    exact Subtype.ext r.property
  right_inv t := by
    apply Subtype.ext
    funext i
    exact t.property i

@[simp] theorem compatibleAssignmentEquiv_apply (p : FactorialPartition n)
    {α : Type*} (a : p.Roots → α) (i : Fin n) :
    (p.compatibleAssignmentEquiv α a).val i=a ⟨p.root i,p.root_root i⟩ := rfl

@[simp] theorem compatibleAssignmentEquiv_symm_apply (p : FactorialPartition n)
    {α : Type*} (t : {t : Fin n → α // p.Compatible t}) (r : p.Roots) :
    (p.compatibleAssignmentEquiv α).symm t r=t.val r.val := rfl

end PolynomialWigner.FactorialPartition
