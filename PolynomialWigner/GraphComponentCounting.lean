import PolynomialWigner.WalkSupport
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Finite graph component counting for families of overlapping trace walks. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {V : Type*} (G : SimpleGraph V)

/-- Inclusion of the graph induced by a connected component. -/
def componentEmbedding (c : G.ConnectedComponent) : G.induce c.supp ↪g G where
  toEmbedding := ⟨Subtype.val,Subtype.val_injective⟩
  map_rel_iff' := Iff.rfl

/-- Edges in different connected components remain distinct after inclusion. -/
lemma componentEdges_injective : Function.Injective
    (fun p : Σ c : G.ConnectedComponent, (G.induce c.supp).edgeSet =>
      (componentEmbedding G p.1).mapEdgeSet p.2) := by
  intro ⟨c,e⟩ ⟨d,f⟩ h
  have hcd : c=d := by
    rcases e with ⟨e,he⟩
    rcases f with ⟨f,hf⟩
    induction e using Sym2.inductionOn with | hf x y =>
      induction f using Sym2.inductionOn with | hf z w =>
        have hv := congrArg Subtype.val h
        change s(x.val,y.val)=s(z.val,w.val) at hv
        rcases Sym2.eq_iff.mp hv with hv | hv
        · exact (x.property.symm.trans (hv.1 ▸ z.property))
        · exact (x.property.symm.trans (hv.1 ▸ w.property))
  subst d
  have hef := (componentEmbedding G c).mapEdgeSet.injective h
  exact congrArg (Sigma.mk c) hef

/-- A finite graph has at most one more vertex per component than edges. -/
theorem graph_card_vertices_le_edges_add_components [Fintype V] :
    Fintype.card V ≤ Nat.card G.edgeSet+Nat.card G.ConnectedComponent := by
  classical
  letI : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk Quot.mk_surjective
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype (G.induce c.supp).edgeSet := Fintype.ofFinite _
  have hv : ∑ c : G.ConnectedComponent,Fintype.card c.supp=Fintype.card V := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
  have he : ∑ c : G.ConnectedComponent,Fintype.card (G.induce c.supp).edgeSet≤Fintype.card G.edgeSet := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_le_of_injective _ (componentEdges_injective G)
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun (c : G.ConnectedComponent) _ =>
    c.connected_induce_supp.card_vert_le_card_edgeSet_add_one)
  simp only [Nat.card_eq_fintype_card,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,hv] at hc
  simp only [Nat.card_eq_fintype_card]
  exact hc.trans (Nat.add_le_add_right he _)

end PolynomialWigner
