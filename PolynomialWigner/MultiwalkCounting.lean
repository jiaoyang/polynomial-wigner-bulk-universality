import PolynomialWigner.MultiwalkSupport

/-! Sharp dimension powers for nonisolated singleton-free walk families. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {α ι : Type*} [LinearOrder α] [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def multiwalkEdgeLabel {n : ℕ} (w : ι → Fin (n+1) → α) (p : ι×Fin n) : α×α :=
  orderedEdge (w p.1 p.2.castSucc) (w p.1 p.2.succ)

def multiwalkEdgeMultiplicity {n : ℕ} (w : ι → Fin (n+1) → α) (e : α×α) : ℕ :=
  (Finset.univ.filter (fun p : ι×Fin n => multiwalkEdgeLabel w p=e)).card

lemma multiwalkEdgeLabel_mem {n : ℕ} (w : ι → Fin (n+1) → α) (p : ι×Fin n) :
    multiwalkEdgeLabel w p∈multiwalkEdges w :=
  Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p.2,Finset.mem_univ _,rfl⟩⟩

lemma sum_multiwalkEdgeMultiplicity {n : ℕ} (w : ι → Fin (n+1) → α) :
    (∑ e∈multiwalkEdges w,multiwalkEdgeMultiplicity w e)=Fintype.card ι*n := by
  have hf := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=multiwalkEdges w)
    (f:=multiwalkEdgeLabel w) (fun p _=>multiwalkEdgeLabel_mem w p)
  simpa only [multiwalkEdgeMultiplicity,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using hf.symm

lemma twice_multiwalk_edges_le {n : ℕ} (w : ι → Fin (n+1) → α)
    (hno : ∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e) :
    2*(multiwalkEdges w).card≤Fintype.card ι*n := by
  have h := Finset.sum_le_sum hno
  rw [sum_multiwalkEdgeMultiplicity] at h
  simpa only [Finset.sum_const,smul_eq_mul,mul_comm] using h

/-- Every nonisolated family of 2q walks with no singleton edge uses at most
q(n+1) distinct vertex labels. This includes closed trace walks. -/
theorem multiwalk_vertices_card_le {q n : ℕ} (w : Fin (2*q) → Fin (n+1) → α)
    (hno : ∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e)
    (hoverlap : ∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b))) :
    (multiwalkVertices w).card≤q*(n+1) := by
  have hv := multiwalk_vertices_le_edges_add_components w
  have he := twice_multiwalk_edges_le w hno
  have hc := twice_multiwalk_components_le w hoverlap
  simp only [Fintype.card_fin] at he hc
  nlinarith

/-- A family with few vertices factors through that many abstract labels. -/
theorem exists_multiwalk_factorization [Nonempty α] {n r : ℕ}
    (w : ι → Fin (n+1) → α) (hw : (multiwalkVertices w).card≤r) :
    ∃ (a : Fin r → α) (b : ι → Fin (n+1) → Fin r), ∀i j,a (b i j)=w i j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(multiwalkVertices w)≤Fintype.card (Fin r) by simpa using hw)
  let a : Fin r → α := Function.extend e (fun x : ↥(multiwalkVertices w)=>x.val)
    (fun _ => Classical.choice inferInstance)
  let b : ι → Fin (n+1) → Fin r := fun i j =>e (multiwalkVertex w i j)
  refine ⟨a,b,?_⟩
  intro i j
  exact e.injective.extend_apply _ _ _

/-- The ambient dimension appears only to the power of the number of distinct
vertices; all remaining factors depend on the number and length of walks. -/
theorem card_multiwalks_support_le [Fintype α] [Nonempty α] (n r : ℕ) :
    (Finset.univ.filter (fun w : ι → Fin (n+1) → α =>
      (multiwalkVertices w).card≤r)).card≤
      (Fintype.card α)^r*r^(Fintype.card ι*(n+1)) := by
  classical
  let encode : (Fin r → α)×(ι → Fin (n+1) → Fin r) → (ι → Fin (n+1) → α) :=
    fun p i j =>p.1 (p.2 i j)
  have hs : Finset.univ.filter (fun w : ι → Fin (n+1) → α =>
      (multiwalkVertices w).card≤r) ⊆ Finset.univ.image encode := by
    intro w hw
    obtain ⟨a,b,h⟩ := exists_multiwalk_factorization w (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,funext (fun i=>funext (h i))⟩
  apply (Finset.card_le_card hs).trans
  simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ←pow_mul,Nat.mul_comm (n+1)] using (Finset.card_image_le (s:=Finset.univ) (f:=encode))

/-- The full good-family count needed for arbitrary centered trace moments. -/
theorem card_singletonFree_overlapping_multiwalks_le [Fintype α] [Nonempty α] (q n : ℕ) :
    (Finset.univ.filter (fun w : Fin (2*q) → Fin (n+1) → α =>
      (∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e) ∧
      (∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b))))).card≤
      (Fintype.card α)^(q*(n+1))*(q*(n+1))^(2*q*(n+1)) := by
  have hc := card_multiwalks_support_le (ι:=Fin (2*q)) (α:=α) n (q*(n+1))
  simp only [Fintype.card_fin] at hc
  apply (Finset.card_le_card ?_).trans hc
  intro w hw
  obtain ⟨hno,hoverlap⟩ := (Finset.mem_filter.mp hw).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,multiwalk_vertices_card_le w hno hoverlap⟩

end PolynomialWigner
