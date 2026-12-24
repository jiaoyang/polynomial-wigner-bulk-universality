import PolynomialWigner.NoncrossingWalkPairing

/-! Each opening of a leading walk discovers a previously unused vertex.
This gives the injective labels in the tree-walk enumeration. -/
noncomputable section
namespace PolynomialWigner
variable {α : Type*} [LinearOrder α]

def walkPrefix {n r : ℕ} (w : Fin (n+1) → α) (hr : r ≤ n) : Fin (r+1) → α :=
  fun j=>w (Fin.castLE (Nat.add_le_add_right hr 1) j)

theorem maximal_walk_prefix_of_le {n r : ℕ} (w : Fin (n+1) → α) (hr : r ≤ n)
    (hmax : (wordSupport w).card=(walkEdges w).card+1) :
    (wordSupport (walkPrefix w hr)).card=(walkEdges (walkPrefix w hr)).card+1 := by
  induction n generalizing r with
  | zero =>
    have hr0 : r=0 := by omega
    subst r
    simpa only [walkPrefix,Fin.castLE_rfl] using hmax
  | succ n ih =>
    by_cases hfull : r=n+1
    · subst r
      simpa only [walkPrefix,Fin.castLE_rfl] using hmax
    · have hprev : r ≤ n := by omega
      let v : Fin (n+1) → α := fun j=>w j.castSucc
      have heq : walkPrefix v hprev=walkPrefix w hr := by
        funext j
        apply congrArg w
        apply Fin.ext
        rfl
      have hh := ih v hprev (maximal_walk_prefix w hmax).1
      rw [heq] at hh
      exact hh

/-- An opening step has a new terminal vertex, including against the root
and every previously opened vertex. -/
theorem leading_walk_opening_fresh {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (i : Fin (2*m)) (hi : i.val < (leadingWalkMate w hg hv i).val)
    (j : Fin (2*m+1)) (hj : j.val ≤ i.val) : w j≠w i.succ := by
  have hmax : (wordSupport w).card=(walkEdges w).card+1 := by
    rw [hv,leading_walk_edge_count w hg hv]
  let v := walkPrefix w (Nat.succ_le_of_lt i.isLt)
  have hp := maximal_walk_prefix_of_le w (Nat.succ_le_of_lt i.isLt) hmax
  have hnew := (maximal_walk_prefix v hp).2
  have hedge : orderedEdge (v (Fin.last i.val).castSucc) (v (Fin.last (i.val+1)))∉
      walkEdges (fun t : Fin (i.val+1)=>v t.castSucc) := by
    intro he
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp he
    let u : Fin (2*m) := ⟨t.val,t.isLt.trans i.isLt⟩
    have hue : orderedEdge (w u.castSucc) (w u.succ)=orderedEdge (w i.castSucc) (w i.succ) := by
      convert ht using 1
    have hui : u≠i := fun h=>by
      have hh := congrArg Fin.val h
      have huval : u.val=t.val := rfl
      omega
    have hmate := leadingWalkMate_unique w hg hv i u hui hue
    have huval : u.val=t.val := rfl
    have hh := congrArg Fin.val hmate
    omega
  have hfresh := hnew hedge
  have hjmem : w j∈wordSupport (fun t : Fin (i.val+1)=>v t.castSucc) := by
    apply Finset.mem_image.mpr
    refine ⟨⟨j.val,by omega⟩,Finset.mem_univ _,?_⟩
    apply congrArg w
    apply Fin.ext
    rfl
  intro heq
  apply hfresh
  convert heq ▸ hjmem using 1

end PolynomialWigner
