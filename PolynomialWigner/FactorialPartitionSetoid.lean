import PolynomialWigner.FactorialPartitionFormula
import Mathlib.Data.Finset.Max

/-! The canonical least-element representation enumerates all set partitions:
it is equivalent to arbitrary equivalence relations on the finite label set. -/
noncomputable section
open scoped Classical

namespace PolynomialWigner.FactorialPartition
variable {n : ℕ}

/-- Two labels belong to the same block exactly when they have the same root. -/
def toSetoid (p : FactorialPartition n) : Setoid (Fin n) where
  r i j := p.root i = p.root j
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

private def equivalenceClass (s : Setoid (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => s.r i j)

private theorem equivalenceClass_nonempty (s : Setoid (Fin n)) (i : Fin n) :
    (equivalenceClass s i).Nonempty :=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.refl i⟩⟩

private theorem equivalenceClass_eq (s : Setoid (Fin n)) {i j : Fin n}
    (h : s.r i j) : equivalenceClass s i = equivalenceClass s j := by
  ext k
  simp only [equivalenceClass,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun hi => s.trans (s.symm h) hi,fun hj => s.trans h hj⟩

private def least (s : Setoid (Fin n)) (i : Fin n) : Fin n :=
  (equivalenceClass s i).min' (equivalenceClass_nonempty s i)

private theorem related_least (s : Setoid (Fin n)) (i : Fin n) :
    s.r i (least s i) := by
  have h := Finset.min'_mem (equivalenceClass s i) (equivalenceClass_nonempty s i)
  simpa only [equivalenceClass,Finset.mem_filter,Finset.mem_univ,true_and] using h

private theorem least_eq_of_related (s : Setoid (Fin n)) {i j : Fin n}
    (h : s.r i j) : least s i = least s j := by
  unfold least
  congr 1
  exact equivalenceClass_eq s h

/-- Every equivalence relation has the canonical least-element representative map. -/
def ofSetoid (s : Setoid (Fin n)) : FactorialPartition n where
  root := least s
  root_le i := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.refl i⟩)
  root_root i := least_eq_of_related s (s.symm (related_least s i))

@[simp] theorem toSetoid_ofSetoid (s : Setoid (Fin n)) : (ofSetoid s).toSetoid = s := by
  apply Setoid.ext
  intro i j
  change least s i = least s j ↔ s.r i j
  constructor
  · intro h
    exact s.trans (related_least s i) (h ▸ s.symm (related_least s j))
  · exact least_eq_of_related s

@[simp] theorem ofSetoid_toSetoid (p : FactorialPartition n) : ofSetoid p.toSetoid = p := by
  apply FactorialPartition.ext
  funext i
  change least p.toSetoid i = p.root i
  apply le_antisymm
  · apply Finset.min'_le
    simp only [equivalenceClass,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (p.root_root i).symm
  · apply Finset.le_min'
    intro j hj
    have h : p.root i = p.root j := by
      simpa only [equivalenceClass,Finset.mem_filter,Finset.mem_univ,true_and,toSetoid] using hj
    rw [h]
    exact p.root_le j

/-- In particular, the partition formula ranges over every set partition exactly once. -/
def setoidEquiv : FactorialPartition n ≃ Setoid (Fin n) where
  toFun := toSetoid
  invFun := ofSetoid
  left_inv := ofSetoid_toSetoid
  right_inv := toSetoid_ofSetoid

end PolynomialWigner.FactorialPartition
