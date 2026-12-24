import PolynomialWigner.ColoredPairingSplit
import PolynomialWigner.FockIndexedRecursion

/-! Exact recursive counting of color-compatible noncrossing matchings. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace NoncrossingPairing
variable {α : Type*}
set_option maxHeartbeats 1000000

/-- The first partner with the first position removed from the index set. -/
def firstIndex {n : ℕ} (P : NoncrossingPairing (n+1)) : Fin n :=
  ⟨(P.mate 0).val-1,by
    have hh := (P.mate 0).isLt
    have hn : (P.mate 0).val≠0 := fun he=>P.no_fixed 0 (Fin.ext he)
    omega⟩

theorem firstIndex_eq_iff {n : ℕ} (P : NoncrossingPairing (n+1)) (j : Fin n) :
    P.firstIndex=j ↔ (P.mate 0).val=j.val+1 := by
  have hn : (P.mate 0).val≠0 := fun he=>P.no_fixed 0 (Fin.ext he)
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change (P.mate 0).val-1=j.val at hv
    omega
  · intro h
    apply Fin.ext
    change (P.mate 0).val-1=j.val
    omega

/-- Transporting the length does not change a prescribed partner fiber. -/
theorem card_first_fiber_cast {n m : ℕ} [NeZero n] [NeZero m]
    (h : n=m) (c : Fin n → α) (a : ℕ) :
    Fintype.card {P : Colored c // (P.val.mate 0).val=a}=
      Fintype.card {P : Colored (fun i : Fin m=>c (Fin.cast h.symm i)) // (P.val.mate 0).val=a} := by
  subst m
  rfl

/-- A fixed first-partner fiber has the product count of its two intervals. -/
theorem card_firstIndex [DecidableEq α] {n : ℕ} (c : Fin (n+1) → α) (j : Fin n) :
    Fintype.card {P : Colored c // P.val.firstIndex=j}=
      if c 0=c j.succ then
        Fintype.card (Colored (Fock.prefixColors (fun i=>c i.succ) j))*
          Fintype.card (Colored (Fock.suffixColors (fun i=>c i.succ) j)) else 0 := by
  classical
  let b := n-(j.val+1)
  have hlen : j.val+b+2=n+1 := by dsimp [b]; omega
  let c' : Fin (j.val+b+2) → α := fun i=>c (Fin.cast hlen i)
  have he : Fintype.card {P : Colored c // P.val.firstIndex=j}=
      Fintype.card {P : Colored c // (P.val.mate 0).val=j.val+1} :=
    Fintype.card_congr ((Equiv.refl (Colored c)).subtypeEquiv
      (fun P=>P.val.firstIndex_eq_iff j))
  rw [he,card_first_fiber_cast hlen.symm c (j.val+1)]
  change Fintype.card {P : Colored c' // (P.val.mate 0).val=j.val+1}=_
  rw [card_firstColored]
  have hroot : c' ⟨j.val+1,by omega⟩=c j.succ := by
    apply congrArg c
    apply Fin.ext
    rfl
  have hzero : c' 0=c 0 := by
    apply congrArg c
    apply Fin.ext
    rfl
  have hi : insideColors c'=Fock.prefixColors (fun i=>c i.succ) j := by
    funext i
    apply congrArg c
    apply Fin.ext
    rfl
  have ho : outsideColors c'=Fock.suffixColors (fun i=>c i.succ) j := by
    funext i
    apply congrArg c
    apply Fin.ext
    simp only [outsideColors,c',Fock.suffixColors,Fin.val_succ,Fin.coe_cast,Fin.val_mk]
    omega
  rw [hroot,hzero,hi,ho]
  simp only [eq_comm]

/-- Exact cardinal recursion, including the zero count for incompatible
colors. The sum is over every possible first partner once. -/
theorem card_colored_succ [DecidableEq α] {n : ℕ} (c : Fin (n+1) → α) :
    Fintype.card (Colored c)=∑ j : Fin n,
      if c 0=c j.succ then
        Fintype.card (Colored (Fock.prefixColors (fun i=>c i.succ) j))*
          Fintype.card (Colored (Fock.suffixColors (fun i=>c i.succ) j)) else 0 := by
  classical
  have hc := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun P : Colored c=>P.val.firstIndex)).symm
  rw [Fintype.card_sigma] at hc
  exact hc.trans (Finset.sum_congr rfl (fun j _=>card_firstIndex c j))

/-- There is exactly one empty matching, and its color condition is vacuous. -/
theorem card_colored_zero (c : Fin 0 → α) : Fintype.card (Colored c)=1 := by
  let P : NoncrossingPairing 0 :=
    {mate:=Fin.elim0,involutive:=fun i=>Fin.elim0 i,no_fixed:=fun i=>Fin.elim0 i,
      noncrossing:=fun i=>Fin.elim0 i}
  letI : Unique (Colored c) :=
    {default:=⟨P,fun i=>Fin.elim0 i⟩,
      uniq:=fun Q=>Subtype.ext (NoncrossingPairing.ext (funext (fun i=>Fin.elim0 i)))}
  exact Fintype.card_unique

end NoncrossingPairing
end PolynomialWigner
