import PolynomialWigner.CenteredColoredWalks
import PolynomialWigner.MultiwalkCounting

/-! The actual centered walk moment is supported on the nonisolated,
singleton-free diagrams counted by the graph argument. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

def goodCenteredWalks (N q n : ℕ) : Finset (Fin (2*q)→Fin (n+1)→Fin N) := by
  classical
  exact Finset.univ.filter (fun w=>
    (∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e) ∧
    (∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b))))

set_option maxHeartbeats 1000000 in
 theorem card_goodCenteredWalks_le {N : ℕ} (hN : 0<N) (q n : ℕ) :
    (goodCenteredWalks N q n).card≤N^(q*(n+1))*(q*(n+1))^(2*q*(n+1)) := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hc := card_multiwalks_support_le (ι:=Fin (2*q)) (α:=Fin N) n (q*(n+1))
  simp only [Fintype.card_fin] at hc
  have hsub : goodCenteredWalks N q n ⊆ Finset.univ.filter
      (fun w : Fin (2*q)→Fin (n+1)→Fin N=>(multiwalkVertices w).card≤q*(n+1)) := by
    intro w hw
    have hh : (∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e) ∧
        (∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b))) := by
      simpa only [goodCenteredWalks,Finset.mem_filter,Finset.mem_univ,true_and] using hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,multiwalk_vertices_card_le w hh.1 hh.2⟩
  exact (Finset.card_le_card hsub).trans hc

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem integral_centeredColoredWalkProduct_zero_of_bad {N n q : ℕ}
    (c : Fin n→Fin k) (w : Fin (2*q)→Fin (n+1)→Fin N) (δ : Fin (2*q)→Bool)
    (hw : w∉goodCenteredWalks N q n) :
    (∫ω,W.centeredColoredWalkProduct c w δ ω ∂μ)=0 := by
  classical
  have hbad : ¬((∀e∈multiwalkEdges w,2≤multiwalkEdgeMultiplicity w e) ∧
    (∀a,∃b,b≠a ∧ ¬Disjoint (walkEdges (w a)) (walkEdges (w b)))) := by
    simpa only [goodCenteredWalks,Finset.mem_filter,Finset.mem_univ,true_and] using hw
  rcases not_and_or.mp hbad with hn | ho
  · push_neg at hn
    obtain ⟨e,he,hcount⟩ := hn
    obtain ⟨a,_,j,_,hj⟩ : ∃a∈(Finset.univ : Finset (Fin (2*q))),
        ∃j∈(Finset.univ : Finset (Fin n)),orderedEdge (w a j.castSucc) (w a j.succ)=e := by
      simpa only [multiwalkEdges,walkEdges,Finset.mem_biUnion,Finset.mem_image] using he
    have hp : (a,j)∈Finset.univ.filter (fun p : Fin (2*q)×Fin n=>multiwalkEdgeLabel w p=e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have hpos : 0<multiwalkEdgeMultiplicity w e := by
      unfold multiwalkEdgeMultiplicity
      apply Finset.card_pos.mpr
      refine ⟨(a,j),?_⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact hj
    have hone : multiwalkEdgeMultiplicity w e=1 := by omega
    have hle : (Finset.univ.filter (fun p : Fin (2*q)×Fin n=>multiwalkEdgeLabel w p=e)).card≤1 := by
      convert hone.le using 1 <;> congr 1 <;> ext p <;> simp only [multiwalkEdgeMultiplicity,Finset.mem_filter]
    apply W.integral_centeredColoredWalkProduct_zero_of_unique c w δ a j
    intro b l hbl
    have hbp : (b,l)∈Finset.univ.filter (fun p : Fin (2*q)×Fin n=>multiwalkEdgeLabel w p=e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbl.trans hj⟩
    have heq := Finset.card_le_one.mp hle (b,l) hbp (a,j) hp
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
  · push_neg at ho
    obtain ⟨a,ha⟩ := ho
    apply W.integral_centeredColoredWalkProduct_zero_of_isolated c w δ a
    intro b hb
    exact ha b hb

end WignerInput
end PolynomialWigner
