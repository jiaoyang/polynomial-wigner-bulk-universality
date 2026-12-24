import PolynomialWigner.ComplexFactorialConvergence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Canonical finite partitions and their factorial coefficients

A partition is represented by its least-element map: the value at each label is
the least label in its block. Inserting the final label either creates a new
singleton or joins exactly one existing block.
-/
noncomputable section
open scoped BigOperators

namespace PolynomialWigner

/-- Canonical set partitions of `Fin n`, represented by the least element of each block. -/
@[ext] structure FactorialPartition (n : ℕ) where
  root : Fin n → Fin n
  root_le : ∀ i, root i ≤ i
  root_root : ∀ i, root (root i) = root i

namespace FactorialPartition

variable {n : ℕ}

instance : Finite (FactorialPartition n) :=
  Finite.of_injective (fun p : FactorialPartition n => p.root)
    (fun _ _ h => FactorialPartition.ext h)

instance : Fintype (FactorialPartition n) := Fintype.ofFinite _
instance : DecidableEq (FactorialPartition n) := Classical.decEq _

instance : Unique (FactorialPartition 0) where
  default := ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  uniq _p := FactorialPartition.ext (funext fun i => Fin.elim0 i)

/-- The roots index the blocks, without repetitions. -/
abbrev Roots (p : FactorialPartition n) := {r : Fin n // p.root r = r}

instance (p : FactorialPartition n) : Fintype p.Roots := Fintype.ofFinite _

/-- The block containing a given root. -/
def block (p : FactorialPartition n) (r : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p.root i = r)

@[simp] theorem mem_block (p : FactorialPartition n) (r i : Fin n) :
    i ∈ p.block r ↔ p.root i = r := by simp [block]

theorem root_mem_block (p : FactorialPartition n) (r : p.Roots) :
    r.val ∈ p.block r.val := by simp [r.property]

theorem mem_own_block (p : FactorialPartition n) (i : Fin n) :
    i ∈ p.block (p.root i) := by simp

theorem blocks_disjoint (p : FactorialPartition n) {r s : Fin n} (h : r ≠ s) :
    Disjoint (p.block r) (p.block s) := by
  apply Finset.disjoint_left.mpr
  intro i hi hs
  exact h ((p.mem_block r i).mp hi |>.symm.trans ((p.mem_block s i).mp hs))

/-- Insert the final label as a singleton (`none`) or into one existing block (`some`). -/
def extend (p : FactorialPartition n) (r : Option p.Roots) : FactorialPartition (n+1) where
  root := Fin.snoc (fun i => (p.root i).castSucc)
    (match r with | none => Fin.last n | some r => r.val.castSucc)
  root_le i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      split <;> exact Fin.le_last _
    · simpa using p.root_le i
  root_root i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · cases r with
      | none => simp
      | some r => simp [r.property]
    · simp [p.root_root]

@[simp] theorem extend_root_castSucc (p : FactorialPartition n) (r : Option p.Roots)
    (i : Fin n) : (p.extend r).root i.castSucc = (p.root i).castSucc := by
  simp [extend]

@[simp] theorem extend_none_root_last (p : FactorialPartition n) :
    (p.extend none).root (Fin.last n) = Fin.last n := by simp [extend]

@[simp] theorem extend_some_root_last (p : FactorialPartition n) (r : p.Roots) :
    (p.extend (some r)).root (Fin.last n) = r.val.castSucc := by simp [extend]

/-- Delete the final label. No earlier block can have the final label as its root. -/
def init (p : FactorialPartition (n+1)) : FactorialPartition n where
  root i := ⟨(p.root i.castSucc).val, lt_of_le_of_lt (p.root_le i.castSucc) i.isLt⟩
  root_le i := p.root_le i.castSucc
  root_root i := by
    apply Fin.ext
    simpa only [] using congrArg (fun j : Fin (n+1) => j.val) (p.root_root i.castSucc)

@[simp] theorem init_root_castSucc (p : FactorialPartition (n+1)) (i : Fin n) :
    (p.init.root i).castSucc = p.root i.castSucc := by rfl

@[simp] theorem init_extend (p : FactorialPartition n) (r : Option p.Roots) :
    (p.extend r).init = p := by
  apply FactorialPartition.ext
  funext i
  apply Fin.ext
  change ((p.extend r).root i.castSucc).val = (p.root i).val
  simp

/-- The uniquely determined insertion choice for the final label. -/
def lastChoice (p : FactorialPartition (n+1)) : Option p.init.Roots :=
  if h : p.root (Fin.last n) = Fin.last n then none else
    some ⟨⟨(p.root (Fin.last n)).val,
      lt_of_le_of_ne (Fin.is_le _) (fun he => h (Fin.ext he))⟩, by
        apply Fin.ext
        simpa only [init] using congrArg (fun j : Fin (n+1) => j.val) (p.root_root (Fin.last n))⟩

theorem extend_init_lastChoice (p : FactorialPartition (n+1)) :
    p.init.extend p.lastChoice = p := by
  apply FactorialPartition.ext
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · unfold lastChoice
    split_ifs with h
    · simpa using h.symm
    · simp only [extend_some_root_last]
      rfl
  · simp

theorem extend_injective : Function.Injective
    (fun x : Σ p : FactorialPartition n, Option p.Roots => x.1.extend x.2) := by
  rintro ⟨p,r⟩ ⟨q,s⟩ h
  have hpq : p = q := by simpa using congrArg init h
  subst q
  have hlast := congrArg (fun t : FactorialPartition (n+1) => t.root (Fin.last n)) h
  have hrs : r = s := by
    cases r with
    | none => cases s with
      | none => rfl
      | some s => exact False.elim ((Fin.castSucc_ne_last s.val) (by simpa using hlast.symm))
    | some r => cases s with
      | none => simp at hlast
      | some s =>
        simp only [extend_some_root_last, Fin.castSucc_inj] at hlast
        exact congrArg some (Subtype.ext hlast)
  subst s
  rfl

/-- All partitions are enumerated once by inserting the final label. -/
def extendEquiv : (Σ p : FactorialPartition n, Option p.Roots) ≃ FactorialPartition (n+1) :=
  Equiv.ofBijective (fun x => x.1.extend x.2)
    ⟨extend_injective, fun p => ⟨⟨p.init,p.lastChoice⟩, extend_init_lastChoice p⟩⟩

/-- The number of labels in a block. -/
def blockSize (p : FactorialPartition n) (r : Fin n) : ℕ :=
  ∑ i : Fin n, if p.root i = r then 1 else 0

theorem blockSize_eq_card (p : FactorialPartition n) (r : Fin n) :
    p.blockSize r = (p.block r).card := by simp [blockSize,block]

theorem blockSize_pos (p : FactorialPartition n) (r : p.Roots) :
    0 < p.blockSize r.val := by
  rw [blockSize_eq_card]
  exact Finset.card_pos.mpr ⟨r.val,p.root_mem_block r⟩

@[simp] theorem blockSize_extend_none_castSucc (p : FactorialPartition n) (i : Fin n) :
    (p.extend none).blockSize i.castSucc = p.blockSize i := by
  unfold blockSize
  rw [Fin.sum_univ_castSucc]
  simp [Ne.symm (Fin.castSucc_ne_last i)]

@[simp] theorem blockSize_extend_none_last (p : FactorialPartition n) :
    (p.extend none).blockSize (Fin.last n) = 1 := by
  unfold blockSize
  rw [Fin.sum_univ_castSucc]
  simp

@[simp] theorem blockSize_extend_some_castSucc (p : FactorialPartition n)
    (r : p.Roots) (i : Fin n) :
    (p.extend (some r)).blockSize i.castSucc = p.blockSize i + if r.val = i then 1 else 0 := by
  unfold blockSize
  rw [Fin.sum_univ_castSucc]
  simp

@[simp] theorem blockSize_extend_some_last (p : FactorialPartition n) (r : p.Roots) :
    (p.extend (some r)).blockSize (Fin.last n) = 0 := by
  unfold blockSize
  rw [Fin.sum_univ_castSucc]
  simp

/-- The exact coefficient of a block in the article's formula (4.58). -/
def blockCoefficient (m : ℕ) : ℤ := (-1) ^ (m-1) * (m-1).factorial

@[simp] theorem blockCoefficient_one : blockCoefficient 1 = 1 := by
  norm_num [blockCoefficient]

theorem blockCoefficient_succ {m : ℕ} (hm : 0 < m) :
    blockCoefficient (m+1) = -(m : ℤ) * blockCoefficient m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [blockCoefficient,Nat.succ_eq_add_one,Nat.add_sub_cancel,
    pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Product of the literal signed-factorial block coefficients. -/
def coefficient (p : FactorialPartition n) : ℤ :=
  ∏ r : Fin n, if p.root r = r then blockCoefficient (p.blockSize r) else 1

/-- The coefficient can equivalently be written as a product over the actual blocks. -/
theorem coefficient_eq_prod_roots (p : FactorialPartition n) :
    p.coefficient = ∏ r : p.Roots,
      (-1 : ℤ)^((p.block r.val).card-1) * ((p.block r.val).card-1).factorial := by
  classical
  rw [coefficient,← Finset.prod_filter]
  rw [Finset.prod_subtype (p := fun r => p.root r = r) (F := (inferInstance : Fintype p.Roots)) _ (by simp) (fun r => blockCoefficient (p.blockSize r))]
  simp only [blockCoefficient,blockSize_eq_card]

@[simp] theorem coefficient_extend_none (p : FactorialPartition n) :
    (p.extend none).coefficient = p.coefficient := by
  simp only [coefficient,Fin.prod_univ_castSucc,extend_root_castSucc,
    Fin.castSucc_inj,blockSize_extend_none_castSucc,extend_none_root_last,
    blockSize_extend_none_last,if_true,blockCoefficient_one,mul_one]

theorem coefficient_extend_some (p : FactorialPartition n) (r : p.Roots) :
    (p.extend (some r)).coefficient = -(p.blockSize r.val : ℤ) * p.coefficient := by
  have hterm (i : Fin n) :
      (if (p.extend (some r)).root i.castSucc = i.castSucc then
          blockCoefficient ((p.extend (some r)).blockSize i.castSucc) else 1) =
      (if i = r.val then -(p.blockSize r.val : ℤ) else 1) *
        (if p.root i = i then blockCoefficient (p.blockSize i) else 1) := by
    by_cases hi : i = r.val
    · subst i
      simp [r.property,blockCoefficient_succ (p.blockSize_pos r)]
    · simp [hi,Ne.symm hi]
  rw [coefficient,Fin.prod_univ_castSucc]
  simp only [extend_some_root_last,Fin.castSucc_ne_last,if_false,mul_one]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq',Finset.mem_univ,if_true]
  rfl

/-- A label assignment is constant on each block of the partition. -/
def Compatible {α : Type*} (p : FactorialPartition n) (t : Fin n → α) : Prop :=
  ∀ i, t (p.root i) = t i

@[simp] theorem compatible_extend_none {α : Type*} (p : FactorialPartition n)
    (t : Fin n → α) (a : α) :
    (p.extend none).Compatible (Fin.snoc t a) ↔ p.Compatible t := by
  unfold Compatible
  rw [Fin.forall_iff_castSucc]
  simp

@[simp] theorem compatible_extend_some {α : Type*} (p : FactorialPartition n)
    (r : p.Roots) (t : Fin n → α) (a : α) :
    (p.extend (some r)).Compatible (Fin.snoc t a) ↔ p.Compatible t ∧ t r.val = a := by
  unfold Compatible
  rw [Fin.forall_iff_castSucc]
  simp [and_comm]

end FactorialPartition
end PolynomialWigner
