import PolynomialWigner.TreeWalkStructure

/-! Discrete potentials on the actual graph of a maximal-vertex walk.
The potential is constructed by extending across each newly discovered
vertex. Consequently every edge is balanced in a closed leading walk. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {α : Type*} [LinearOrder α]

/-- Arbitrary integer increments on the edges of a maximal-vertex walk
integrate to a vertex potential. No abstract tree hypothesis is assumed. -/
theorem maximal_walk_potential {n : ℕ} (w : Fin (n+1) → α)
    (hmax : (wordSupport w).card=(walkEdges w).card+1) (b : α × α → ℤ) :
    ∃φ : α → ℤ, ∀e∈walkEdges w,φ e.2-φ e.1=b e := by
  induction n with
  | zero => exact ⟨fun _=>0,by simp [walkEdges]⟩
  | succ n ih =>
    let v : Fin (n+1) → α := fun j => w j.castSucc
    let a := w (Fin.last (n+1))
    let u := w (Fin.last n).castSucc
    let e := orderedEdge u a
    obtain ⟨hpre,hnew⟩ := maximal_walk_prefix w hmax
    obtain ⟨φ,hφ⟩ := ih v hpre
    have heq : walkEdges w=insert e (walkEdges v) := walkEdges_last w
    by_cases he : e∈walkEdges v
    · refine ⟨φ,?_⟩
      rw [heq,Finset.insert_eq_of_mem he]
      exact hφ
    · have ha : a∉wordSupport v := hnew he
      have hu : u∈wordSupport v := Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,rfl⟩
      have hua : u≠a := fun h=>ha (h ▸ hu)
      let value : ℤ := if u<a then φ u+b e else φ u-b e
      let ψ : α → ℤ := fun x=>if x=a then value else φ x
      have hψu : ψ u=φ u := by simp [ψ,hua]
      have hψa : ψ a=value := by simp [ψ]
      refine ⟨ψ,?_⟩
      intro f hf
      rw [heq] at hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · rcases lt_or_gt_of_ne hua with h | h
        · simp only [e,orderedEdge,min_eq_left h.le,max_eq_right h.le,hψu,hψa]
          dsimp only [value]
          rw [if_pos h]
          simp only [e,orderedEdge,min_eq_left h.le,max_eq_right h.le]
          omega
        · simp only [e,orderedEdge,min_eq_right h.le,max_eq_left h.le,hψu,hψa]
          dsimp only [value]
          rw [if_neg (not_lt.mpr h.le)]
          simp only [e,orderedEdge,min_eq_right h.le,max_eq_left h.le]
          omega
      · obtain ⟨hf₁,hf₂⟩ := walkEdges_endpoints v hf
        have hn₁ : f.1≠a := fun h=>ha (h ▸ hf₁)
        have hn₂ : f.2≠a := fun h=>ha (h ▸ hf₂)
        simpa only [ψ,if_neg hn₁,if_neg hn₂] using hφ f hf

/-- The oriented sum of potential increments telescopes. -/
theorem sum_walk_potential_increments {n : ℕ} (w : Fin (n+1) → α) (φ : α → ℤ) :
    (∑j : Fin n, (φ (w j.succ)-φ (w j.castSucc)))=
      φ (w (Fin.last n))-φ (w 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hp := ih (fun j : Fin (n+1)=>w j.castSucc)
    simp only [Fin.succ_castSucc] at hp ⊢
    rw [hp]
    simp only [Fin.succ_last,Fin.castSucc_zero]
    ring

/-- For a closed maximal-vertex walk, every edge is traversed equally
many times in its two directions. The equality is over actual finite sums. -/
theorem closed_maximal_walk_edge_balance {n : ℕ} (w : Fin (n+1) → α)
    (hmax : (wordSupport w).card=(walkEdges w).card+1)
    (hclosed : w 0=w (Fin.last n)) (e : α × α) :
    (∑j : Fin n, if orderedEdge (w j.castSucc) (w j.succ)=e then
      (if w j.castSucc<w j.succ then (1:ℤ) else -1) else 0)=0 := by
  obtain ⟨φ,hφ⟩ := maximal_walk_potential w hmax (fun f=>if f=e then 1 else 0)
  have hloop := maximal_walk_loopfree w hmax
  have hs := sum_walk_potential_increments w φ
  rw [hclosed,sub_self] at hs
  convert hs using 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : orderedEdge (w j.castSucc) (w j.succ)∈walkEdges w :=
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hv := hφ _ hj
  have hne : w j.castSucc≠w j.succ := by
    intro heq
    have hh := hloop _ hj
    simp only [orderedEdge,heq,min_self,max_self] at hh
    exact hh rfl
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [orderedEdge,min_eq_left h.le,max_eq_right h.le] at hv ⊢
    rw [if_pos h]
    exact hv.symm
  · simp only [orderedEdge,min_eq_right h.le,max_eq_left h.le] at hv ⊢
    rw [if_neg (not_lt.mpr h.le)]
    split_ifs at hv ⊢ <;> omega


/-- The marked multiplicities of the two orientations agree for every
closed maximal walk. -/
theorem closed_maximal_walk_marked_multiplicity {n : ℕ} (w : Fin (n+1) → α)
    (hmax : (wordSupport w).card=(walkEdges w).card+1)
    (hclosed : w 0=w (Fin.last n)) (e : α × α) :
    nonstarMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
      (fun j=>decide (w j.succ<w j.castSucc)) e=
    starMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
      (fun j=>decide (w j.succ<w j.castSucc)) e := by
  have hb := closed_maximal_walk_edge_balance w hmax hclosed e
  have heq :
      (nonstarMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
        (fun j=>decide (w j.succ<w j.castSucc)) e : ℤ)-
      (starMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
        (fun j=>decide (w j.succ<w j.castSucc)) e : ℤ)=
      ∑j : Fin n, if orderedEdge (w j.castSucc) (w j.succ)=e then
        (if w j.castSucc<w j.succ then (1:ℤ) else -1) else 0 := by
    unfold nonstarMultiplicity starMultiplicity
    simp only [Finset.natCast_card_filter,Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : orderedEdge (w j.castSucc) (w j.succ)=e
    · simp only [if_pos he]
      have hne : w j.castSucc≠w j.succ := by
        have hl := maximal_walk_loopfree w hmax _
          (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
        intro h
        simp only [orderedEdge,h,min_self,max_self] at hl
        exact hl rfl
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h,not_lt.mpr h.le]
      · simp [h,not_lt.mpr h.le]
    · simp [he]
  rw [hb] at heq
  omega

/-- Every edge of a closed leading walk occurs once in each direction. -/
theorem leading_walk_oriented_multiplicity {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (hc : w 0=w (Fin.last (2*m))) {e : α × α} (he : e∈walkEdges w) :
    nonstarMultiplicity (fun j : Fin (2*m)=>orderedEdge (w j.castSucc) (w j.succ))
      (fun j=>decide (w j.succ<w j.castSucc)) e=1 ∧
    starMultiplicity (fun j : Fin (2*m)=>orderedEdge (w j.castSucc) (w j.succ))
      (fun j=>decide (w j.succ<w j.castSucc)) e=1 := by
  have hm := closed_maximal_walk_marked_multiplicity w
    (by rw [hv,leading_walk_edge_count w hg hv]) hc e
  have hs := mixed_multiplicity_sum
    (fun j : Fin (2*m)=>orderedEdge (w j.castSucc) (w j.succ))
    (fun j=>decide (w j.succ<w j.castSucc)) e
  rw [leading_walk_edge_multiplicity w hg hv e he] at hs
  omega

end PolynomialWigner
