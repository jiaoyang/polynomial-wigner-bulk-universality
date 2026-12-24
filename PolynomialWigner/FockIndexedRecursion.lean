import PolynomialWigner.FockPairingRecursion

/-! The exact Fock splitting recursion indexed by the partner position. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.Fock
variable {α : Type*}
set_option maxHeartbeats 800000

/-- Letters before and after a marked position. -/
def prefixColors {n : ℕ} (c : Fin n → α) (j : Fin n) (i : Fin j.val) : α := c ⟨i.val,by omega⟩
def suffixColors {n : ℕ} (c : Fin n → α) (j : Fin n) (i : Fin (n-(j.val+1))) : α := c ⟨j.val+1+i.val,by omega⟩

 theorem prefixColors_succ {n : ℕ} (c : Fin (n+1) → α) (j : Fin n) :
    List.ofFn (prefixColors c j.succ)=c 0::List.ofFn (prefixColors (fun i=>c i.succ) j) := by
  rw [List.ofFn_succ]
  congr 1

 theorem suffixColors_succ {n : ℕ} (c : Fin (n+1) → α) (j : Fin n) :
    List.ofFn (suffixColors c j.succ)=List.ofFn (suffixColors (fun i=>c i.succ) j) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,Fin.val_succ]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn,suffixColors,Fin.val_succ,Fin.val_mk]
    apply congrArg c
    apply Fin.ext
    simp only [Fin.val_mk,Fin.val_succ]
    omega

 theorem suffixColors_zero {n : ℕ} (c : Fin (n+1) → α) :
    List.ofFn (suffixColors c 0)=List.ofFn (fun i : Fin n=>c i.succ) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,Fin.val_zero]; omega
  · intro i hi hj
    simp only [List.getElem_ofFn,suffixColors,Fin.val_zero,Fin.val_mk]
    apply congrArg c
    apply Fin.ext
    simp only [Fin.val_mk,Fin.val_succ]
    omega

/-- Every position occurs once in the marked-letter splitting list. -/
theorem sum_wordSplits_ofFn {R : Type*} [AddCommMonoid R] {n : ℕ}
    (c : Fin n → α) (f : List α × α × List α → R) :
    ((wordSplits (List.ofFn c)).map f).sum=
      ∑ j : Fin n,f (List.ofFn (prefixColors c j),c j,List.ofFn (suffixColors c j)) := by
  induction n generalizing f with
  | zero => simp [wordSplits]
  | succ n ih =>
    rw [List.ofFn_succ,wordSplits,List.map_cons,List.sum_cons,List.map_map]
    rw [ih,Fin.sum_univ_succ]
    congr 1
    · rw [suffixColors_zero]
      rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [prefixColors_succ,suffixColors_succ]
      rfl

/-- The free recursion in the exact form needed by finite pairing counts. -/
theorem wordMoment_ofFn_succ {k n : ℕ} (c : Fin (n+1) → Fin k) :
    wordMoment (List.ofFn c)=∑ j : Fin n,
      if c 0=c j.succ then
        wordMoment (List.ofFn (prefixColors (fun i=>c i.succ) j))*
          wordMoment (List.ofFn (suffixColors (fun i=>c i.succ) j)) else 0 := by
  rw [List.ofFn_succ,wordMoment_cons,sum_wordSplits_ofFn]

end PolynomialWigner.Fock
