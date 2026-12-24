import PolynomialWigner.GraphComponentCounting
import PolynomialWigner.NoncrossingWalkPairing

/-! Connected-component bounds for families of overlapping trace walks. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
set_option linter.unusedSectionVars false
variable {α ι : Type*} [LinearOrder α] [Fintype ι] [DecidableEq ι]

def multiwalkVertices {n : ℕ} (w : ι → Fin (n+1) → α) : Finset α :=
  Finset.univ.biUnion (fun a => wordSupport (w a))

def multiwalkEdges {n : ℕ} (w : ι → Fin (n+1) → α) : Finset (α×α) :=
  Finset.univ.biUnion (fun a => walkEdges (w a))

def multiwalkGraph {n : ℕ} (w : ι → Fin (n+1) → α) :
    SimpleGraph ↥(multiwalkVertices w) where
  Adj a b := a≠b ∧ orderedEdge a.val b.val∈multiwalkEdges w
  symm := by intro a b h; exact ⟨h.1.symm,by simpa only [orderedEdge,min_comm,max_comm] using h.2⟩
  loopless := by intro a h; exact h.1 rfl

def multiwalkVertex {n : ℕ} (w : ι → Fin (n+1) → α) (a : ι) (j : Fin (n+1)) :
    ↥(multiwalkVertices w) :=
  ⟨w a j,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩

lemma multiwalk_reachable {n : ℕ} (w : ι → Fin (n+1) → α) (a : ι) (j : Fin (n+1)) :
    (multiwalkGraph w).Reachable (multiwalkVertex w a 0) (multiwalkVertex w a j) := by
  induction j using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ j ih =>
    apply ih.trans
    by_cases he : multiwalkVertex w a j.castSucc=multiwalkVertex w a j.succ
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      exact ⟨he,Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩

def multiwalkComponent {n : ℕ} (w : ι → Fin (n+1) → α) (a : ι) :
    (multiwalkGraph w).ConnectedComponent :=
  (multiwalkGraph w).connectedComponentMk (multiwalkVertex w a 0)

lemma multiwalkVertex_component {n : ℕ} (w : ι → Fin (n+1) → α) (a : ι) (j : Fin (n+1)) :
    (multiwalkGraph w).connectedComponentMk (multiwalkVertex w a j)=multiwalkComponent w a :=
  (SimpleGraph.ConnectedComponent.sound (multiwalk_reachable w a j)).symm

lemma multiwalkComponent_surjective {n : ℕ} (w : ι → Fin (n+1) → α) :
    Function.Surjective (multiwalkComponent w) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp v.property
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
    have he : multiwalkVertex w a j=v := Subtype.ext hj
    exact ⟨a,(multiwalkVertex_component w a j).symm.trans (congrArg _ he)⟩

lemma multiwalkComponent_eq_of_overlap {n : ℕ} (w : ι → Fin (n+1) → α) {a b : ι}
    (h : ¬Disjoint (walkEdges (w a)) (walkEdges (w b))) :
    multiwalkComponent w a=multiwalkComponent w b := by
  obtain ⟨e,ha,hb⟩ := Finset.not_disjoint_iff.mp h
  have hva := (walkEdges_endpoints (w a) ha).1
  have hvb := (walkEdges_endpoints (w b) hb).1
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hva
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hvb
  have he : multiwalkVertex w a j=multiwalkVertex w b k := Subtype.ext (hj.trans hk.symm)
  exact (multiwalkVertex_component w a j).symm.trans
    ((congrArg _ he).trans (multiwalkVertex_component w b k))

/-- If every walk overlaps a different walk, each vertex component contains
at least two distinct walks. -/
theorem twice_multiwalk_components_le {n : ℕ} (w : ι → Fin (n+1) → α)
    (hoverlap : ∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b))) :
    2*Nat.card (multiwalkGraph w).ConnectedComponent≤Fintype.card ι := by
  classical
  letI : Fintype (multiwalkGraph w).ConnectedComponent :=
    Fintype.ofSurjective (multiwalkComponent w) (multiwalkComponent_surjective w)
  have hb (c : (multiwalkGraph w).ConnectedComponent) :
      2≤(Finset.univ.filter (fun a=>multiwalkComponent w a=c)).card := by
    obtain ⟨a,ha⟩ := multiwalkComponent_surjective w c
    obtain ⟨b,hba,hab⟩ := hoverlap a
    have hbc := (multiwalkComponent_eq_of_overlap w hab).symm.trans ha
    apply (show 2=({a,b}:Finset ι).card by simp [Ne.symm hba]).le.trans
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [ha,hbc]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun c _=>hb c)
  have hf := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ)
    (f:=multiwalkComponent w) (fun _ _=>Finset.mem_univ _)
  rw [←hf] at hs
  simpa only [Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_comm] using hs


/-- Canonical ordered endpoints of an unordered pair. -/
def orderedEdgeSym (e : Sym2 α) : α×α :=
  Sym2.lift ⟨orderedEdge,fun a b => by simp only [orderedEdge,min_comm,max_comm]⟩ e

lemma orderedEdgeSym_injective : Function.Injective (orderedEdgeSym (α:=α)) := by
  intro e f
  induction e using Sym2.inductionOn with | hf a b =>
    induction f using Sym2.inductionOn with | hf c d =>
      intro h
      exact Sym2.eq_iff.mpr (orderedEdge_eq_iff.mp h)

/-- Every simple graph edge maps injectively to an occurring unordered label;
diagonal labels are harmless extras on the right. -/
def multiwalkEdgeMap {n : ℕ} (w : ι → Fin (n+1) → α)
    (e : (multiwalkGraph w).edgeSet) : ↥(multiwalkEdges w) :=
  ⟨orderedEdgeSym (e.val.map Subtype.val),by
    rcases e with ⟨e,he⟩
    induction e using Sym2.inductionOn with | hf a b =>
      exact he.2⟩

lemma multiwalkEdgeMap_injective {n : ℕ} (w : ι → Fin (n+1) → α) :
    Function.Injective (multiwalkEdgeMap w) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.map.injective Subtype.val_injective
  apply orderedEdgeSym_injective
  exact congrArg Subtype.val h

/-- Connected walks cost at most one initial vertex per graph component. -/
theorem multiwalk_vertices_le_edges_add_components {n : ℕ}
    (w : ι → Fin (n+1) → α) :
    (multiwalkVertices w).card≤(multiwalkEdges w).card+
      Nat.card (multiwalkGraph w).ConnectedComponent := by
  have hv := graph_card_vertices_le_edges_add_components (multiwalkGraph w)
  have he := Nat.card_le_card_of_injective (multiwalkEdgeMap w) (multiwalkEdgeMap_injective w)
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at he
  simpa only [Fintype.card_coe] using hv.trans (Nat.add_le_add_right he _)

end PolynomialWigner
