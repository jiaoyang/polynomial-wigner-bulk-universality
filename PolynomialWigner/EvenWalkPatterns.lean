import PolynomialWigner.WordPatterns

/-! Relabeling-invariant even closed walk patterns, with the vertex bounds
needed in comparison to a different matrix dimension. -/
noncomputable section
namespace PolynomialWigner
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def EvenWalk {n : ℕ} (w : Fin (n+1) → α) : Prop :=
  ∀i : Fin n,Even (wordMultiplicity
    (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
    (orderedEdge (w i.castSucc) (w i.succ)))

theorem evenWalk_comp_iff {n : ℕ} (f : α → β) (hf : Function.Injective f)
    (w : Fin (n+1) → α) : EvenWalk (fun i=>f (w i)) ↔ EvenWalk w := by
  unfold EvenWalk
  simp_rw [walk_edge_multiplicity_comp f hf]

theorem EvenWalk.singletonFree {n : ℕ} {w : Fin (n+1) → α} (h : EvenWalk w) :
    SingletonFreeWalk w := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have hp := wordMultiplicity_pos_of_mem
    (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
    (orderedEdge (w i.castSucc) (w i.succ))
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨a,ha⟩ := h i
  omega

theorem wordSupport_patternVertex {n : ℕ} (s : Fin n → Fin n) :
    wordSupport (patternVertex s)=Finset.univ := by
  ext u
  simp only [Finset.mem_univ,iff_true]
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp u.property
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext hi⟩

theorem pattern_fiber_reconstruct {n : ℕ} (s : Fin n → Fin n)
    (hs : wordPattern s=s) (w : {w : Fin n → α // wordPattern w=s}) :
    (fun i=>patternWordToEmbedding s hs w (patternVertex s i))=w.val := by
  funext i
  change w.val (s i)=w.val i
  have h := wordPattern_spec w.val i
  simpa only [w.property] using h

theorem card_wordSupport_pattern_fiber {n : ℕ} (s : Fin n → Fin n)
    (hs : wordPattern s=s) (w : {w : Fin n → α // wordPattern w=s}) :
    (wordSupport w.val).card=(wordSupport s).card := by
  rw [←pattern_fiber_reconstruct s hs w]
  rw [card_wordSupport_comp _ (patternWordToEmbedding s hs w).injective]
  have hd : (fun a b : ↥(wordSupport s)=>LinearOrder.toDecidableEq a b)=
      (inferInstance : DecidableEq ↥(wordSupport s)) := Subsingleton.elim _ _
  rw [hd,wordSupport_patternVertex]
  simp

theorem evenWalk_patternVertex_iff {n : ℕ} (s : Fin (n+1) → Fin (n+1)) :
    EvenWalk (patternVertex s) ↔ EvenWalk s := by
  exact (evenWalk_comp_iff Subtype.val Subtype.val_injective (patternVertex s)).symm

theorem evenWalk_pattern_fiber_iff {n : ℕ} (s : Fin (n+1) → Fin (n+1))
    (hs : wordPattern s=s) (w : {w : Fin (n+1) → α // wordPattern w=s}) :
    EvenWalk w.val ↔ EvenWalk s := by
  rw [←pattern_fiber_reconstruct s hs w,
    evenWalk_comp_iff _ (patternWordToEmbedding s hs w).injective,
    evenWalk_patternVertex_iff]

def EvenClosedPattern (m : ℕ) (s : Fin (2*m+1) → Fin (2*m+1)) : Prop :=
  wordPattern s=s ∧ s 0=s (Fin.last (2*m)) ∧ EvenWalk s

theorem EvenClosedPattern.vertex_count {m : ℕ} {s : Fin (2*m+1) → Fin (2*m+1)}
    (hs : EvenClosedPattern m s) : 1≤(wordSupport s).card ∧ (wordSupport s).card≤m+1 := by
  constructor
  · apply Finset.card_pos.mpr
    exact ⟨s 0,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩
  · have h := singletonFree_walk_vertex_card_le s hs.2.2.singletonFree
    have hd : (fun a b : Fin (2*m+1)=>LinearOrder.toDecidableEq a b)=
        (inferInstance : DecidableEq (Fin (2*m+1))) := Subsingleton.elim _ _
    rw [hd] at h
    exact h

end PolynomialWigner
