import PolynomialWigner.CanonicalPairingWalk

/-! Injective relabeling preserves the actual walk fibers and leading
conditions; labels need not respect either ambient linear order. -/
noncomputable section
namespace PolynomialWigner
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Unordered edge equality is preserved and reflected by an injection. -/
theorem orderedEdge_map_eq_iff (f : α → β) (hf : Function.Injective f) (a b c d : α) :
    orderedEdge (f a) (f b)=orderedEdge (f c) (f d) ↔ orderedEdge a b=orderedEdge c d := by
  rw [orderedEdge_eq_iff,orderedEdge_eq_iff]
  constructor
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact Or.inl ⟨hf h₁,hf h₂⟩
    · exact Or.inr ⟨hf h₁,hf h₂⟩
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact Or.inl ⟨congrArg f h₁,congrArg f h₂⟩
    · exact Or.inr ⟨congrArg f h₁,congrArg f h₂⟩

theorem wordSupport_comp {n : ℕ} (f : α → β) (w : Fin n → α) :
    wordSupport (fun j=>f (w j))=(wordSupport w).image f := by
  simp only [wordSupport,Finset.image_image,Function.comp_def]

theorem card_wordSupport_comp {n : ℕ} (f : α → β) (hf : Function.Injective f)
    (w : Fin n → α) : (wordSupport (fun j=>f (w j))).card=(wordSupport w).card := by
  rw [wordSupport_comp,Finset.card_image_of_injective _ hf]

theorem walk_edge_multiplicity_comp {n : ℕ} (f : α → β) (hf : Function.Injective f)
    (w : Fin (n+1) → α) (i : Fin n) :
    wordMultiplicity (fun j : Fin n=>orderedEdge (f (w j.castSucc)) (f (w j.succ)))
      (orderedEdge (f (w i.castSucc)) (f (w i.succ)))=
    wordMultiplicity (fun j : Fin n=>orderedEdge (w j.castSucc) (w j.succ))
      (orderedEdge (w i.castSucc) (w i.succ)) := by
  unfold wordMultiplicity
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,orderedEdge_map_eq_iff f hf]

theorem singletonFreeWalk_comp_iff {n : ℕ} (f : α → β) (hf : Function.Injective f)
    (w : Fin (n+1) → α) : SingletonFreeWalk (fun j=>f (w j)) ↔ SingletonFreeWalk w := by
  constructor
  · intro h e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    have hh := h (orderedEdge (f (w i.castSucc)) (f (w i.succ)))
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [walk_edge_multiplicity_comp f hf w i] at hh
    exact hh
  · intro h e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [walk_edge_multiplicity_comp f hf w i]
    exact h _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

namespace NoncrossingPairing

theorem vertex_singletonFree {n : ℕ} (P : NoncrossingPairing n) : SingletonFreeWalk P.vertex := by
  exact (singletonFreeWalk_comp_iff Subtype.val Subtype.val_injective P.vertex).mp
    P.canonicalWalk_singletonFree

theorem vertex_support_card {m : ℕ} (P : NoncrossingPairing (2*m)) :
    (wordSupport P.vertex).card=m+1 := by
  have hh := card_wordSupport_comp Subtype.val Subtype.val_injective P.vertex
  have hh' : (wordSupport P.vertex).card=(wordSupport P.canonicalWalk).card := by
    convert hh.symm using 1 <;> congr 1 <;> ext v <;> simp only [wordSupport,Finset.mem_image,canonicalWalk]
  exact hh'.trans P.canonicalWalk_vertex_count

/-- The canonical vertex map fixes every vertex label. -/
theorem vertex_label_fixed {n : ℕ} (P : NoncrossingPairing n) (v : ↥P.vertexLabels) :
    P.vertex v.val=v := by
  apply Subtype.ext
  apply Fin.ext
  change P.vertexNat v.val.val=v.val.val
  have hv := v.property
  change v.val∈insert 0 (P.openingSteps.image Fin.succ) at hv
  rw [Finset.mem_insert] at hv
  rcases hv with h | h
  · rw [h]
    exact P.vertexNat_zero
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact P.vertexNat_succ_open i (Finset.mem_filter.mp hi).2

end NoncrossingPairing
end PolynomialWigner
