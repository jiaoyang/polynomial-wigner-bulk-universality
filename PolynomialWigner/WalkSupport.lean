import PolynomialWigner.WeightedMomentCombinatorics
import Mathlib.Data.Fin.Tuple.Basic

/-! The dimension-saving combinatorics of matrix trace walks. Repeated edge
labels imply few distinct vertices because each new vertex requires a new edge.
Diagonal steps and repeated vertices are included. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {α : Type*} [LinearOrder α]

def orderedEdge (a b : α) : α × α := (min a b,max a b)

def walkEdges {n : ℕ} (w : Fin (n+1) → α) : Finset (α × α) :=
  Finset.univ.image (fun j : Fin n => orderedEdge (w j.castSucc) (w j.succ))

theorem walkEdges_endpoints {n : ℕ} (w : Fin (n+1) → α) {e : α × α} (he : e ∈ walkEdges w) :
    e.1 ∈ wordSupport w ∧ e.2 ∈ wordSupport w := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  have h₁ : w j.castSucc ∈ wordSupport w := Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩
  have h₂ : w j.succ ∈ wordSupport w := Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,rfl⟩
  rcases le_total (w j.castSucc) (w j.succ) with h | h
  · simpa only [orderedEdge,min_eq_left h,max_eq_right h] using And.intro h₁ h₂
  · simpa only [orderedEdge,min_eq_right h,max_eq_left h] using And.intro h₂ h₁

theorem wordSupport_last {n : ℕ} (w : Fin (n+2) → α) :
    wordSupport w=insert (w (Fin.last (n+1))) (wordSupport (fun j : Fin (n+1) => w j.castSucc)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact Finset.mem_image.mpr ⟨Fin.last (n+1),Finset.mem_univ _,hx.symm⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩

theorem walkEdges_last {n : ℕ} (w : Fin (n+2) → α) :
    walkEdges w=insert (orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1))))
      (walkEdges (fun j : Fin (n+1) => w j.castSucc)) := by
  ext e
  constructor
  · intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.succ_last] using Finset.mem_insert_self
        (orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1))))
        (walkEdges (fun j : Fin (n+1) => w j.castSucc))
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro he
    rcases Finset.mem_insert.mp he with he | he
    · refine Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,?_⟩
      simpa only [Fin.succ_last] using he.symm
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨j.castSucc,Finset.mem_univ _,rfl⟩

/-- The vertices of a walk are at most one more than its distinct unordered
edge labels, including diagonal labels. No graph simplicity assumption occurs. -/
theorem walk_vertex_card_le_edge_card_add_one {n : ℕ} (w : Fin (n+1) → α) :
    (wordSupport w).card≤(walkEdges w).card+1 := by
  induction n with
  | zero => simp [wordSupport,walkEdges,Finset.univ_unique]
  | succ n ih =>
    let v : Fin (n+1) → α := fun j => w j.castSucc
    have hprev := ih v
    rw [wordSupport_last,walkEdges_last]
    change (insert (w (Fin.last (n+1))) (wordSupport v)).card≤
      (insert (orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1)))) (walkEdges v)).card+1
    by_cases hlast : w (Fin.last (n+1))∈wordSupport v
    · rw [Finset.insert_eq_of_mem hlast]
      exact hprev.trans (Nat.add_le_add_right (Finset.card_le_card (Finset.subset_insert _ _)) 1)
    · have hedge : orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1)))∉walkEdges v := by
        intro he
        obtain ⟨h₁,h₂⟩ := walkEdges_endpoints v he
        rcases le_total (w (Fin.last n).castSucc) (w (Fin.last (n+1))) with h | h
        · exact hlast (by simpa only [orderedEdge,max_eq_right h] using h₂)
        · exact hlast (by simpa only [orderedEdge,min_eq_right h] using h₁)
      rw [Finset.card_insert_of_not_mem hlast,Finset.card_insert_of_not_mem hedge]
      omega

/-- With every edge used at least twice, a length-2m trace walk has at most
m+1 distinct vertices. -/
theorem singletonFree_walk_vertex_card_le {m : ℕ} (w : Fin (2*m+1) → α)
    (hno : ∀e ∈ walkEdges w,
      2≤wordMultiplicity (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e) :
    (wordSupport w).card≤m+1 := by
  have he := twice_wordSupport_card_le
    (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) hno
  change 2*(walkEdges w).card≤2*m at he
  have hv := walk_vertex_card_le_edge_card_add_one w
  omega

/-- A word using at most r labels factors through a set of r abstract labels.
Padding uses only the ambient type's nonemptiness. -/
theorem exists_word_factorization [Nonempty α] {n r : ℕ} (w : Fin n → α)
    (hw : (wordSupport w).card≤r) :
    ∃ (a : Fin r → α) (b : Fin n → Fin r), ∀j, a (b j)=w j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(wordSupport w)≤Fintype.card (Fin r) by simpa using hw)
  let a : Fin r → α := Function.extend e (fun x : ↥(wordSupport w) => x.val) (fun _ => Classical.choice inferInstance)
  let b : Fin n → Fin r := fun j => e ⟨w j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  refine ⟨a,b,?_⟩
  intro j
  exact e.injective.extend_apply _ _ _

/-- The number of words using at most r distinct labels has the correct
ambient-dimension power. The remaining constant depends only on word length. -/
theorem card_words_support_le [Fintype α] [Nonempty α] (n r : ℕ) :
    (Finset.univ.filter (fun w : Fin n → α => (wordSupport w).card≤r)).card≤
      (Fintype.card α)^r*r^n := by
  classical
  let encode : (Fin r → α) × (Fin n → Fin r) → (Fin n → α) := fun p j => p.1 (p.2 j)
  have hs : Finset.univ.filter (fun w : Fin n → α => (wordSupport w).card≤r) ⊆
      Finset.univ.image encode := by
    intro w hw
    obtain ⟨a,b,h⟩ := exists_word_factorization w (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,funext h⟩
  exact (Finset.card_le_card hs).trans (by simpa only [Finset.card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin] using (Finset.card_image_le (s:=Finset.univ) (f:=encode)))

/-- Singleton-free length-2m walks have at most N^(m+1) times a constant
number of vertex assignments, including all diagonal and nonclosed walks. -/
theorem card_singletonFree_walks_le [Fintype α] [Nonempty α] (m : ℕ) :
    (Finset.univ.filter (fun w : Fin (2*m+1) → α => ∀e ∈ walkEdges w,
      2≤wordMultiplicity (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e)).card≤
      (Fintype.card α)^(m+1)*(m+1)^(2*m+1) := by
  apply (Finset.card_le_card ?_).trans (card_words_support_le (α:=α) (2*m+1) (m+1))
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    singletonFree_walk_vertex_card_le w (Finset.mem_filter.mp hw).2⟩

end PolynomialWigner
