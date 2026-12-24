import PolynomialWigner.LeadingWalkLabels
import PolynomialWigner.LeadingMomentCount
import Mathlib.Data.Fintype.CardEmbedding

/-! Exact enumeration of the surviving colored tree diagrams.  The count is
an injection count times the number of color-compatible noncrossing pairings. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

namespace LeadingClosedWalk
variable {N m k : ℕ} (L : LeadingClosedWalk (Fin N) m)

theorem colored_singletonFree_iff (c : Fin (2*m) → Fin k) :
    (∀a∈wordSupport (WignerInput.coloredWalkEntryLabel c L.walk),
      2≤wordMultiplicity (WignerInput.coloredWalkEntryLabel c L.walk) a) ↔
    ∀i, c (L.pairing.mate i)=c i := by
  classical
  let f := WignerInput.coloredWalkEntryLabel c L.walk
  have heq (i : Fin (2*m)) :
      orderedEdge (L.walk (L.pairing.mate i).castSucc) (L.walk (L.pairing.mate i).succ)=
        orderedEdge (L.walk i.castSucc) (L.walk i.succ) :=
    leadingWalkMate_edge L.walk L.singletonFree L.vertex_count i
  constructor
  · intro h i
    by_contra hc
    have hcard : wordMultiplicity f (f i)=1 := by
      change (Finset.univ.filter (fun j=>f j=f i)).card=1
      have hset : Finset.univ.filter (fun j=>f j=f i)={i} := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        constructor
        · intro hji
          by_contra hne
          have hed := congrArg (fun a : EntryIndex k N=>a.2.val) hji
          have hp : j=L.pairing.mate i :=
            leadingWalkMate_unique L.walk L.singletonFree L.vertex_count i j hne hed
          have hcol := congrArg Prod.fst hji
          change c j=c i at hcol
          exact hc (hp ▸ hcol)
        · rintro rfl; rfl
      rw [hset,Finset.card_singleton]
    have hh := h (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    change 2≤wordMultiplicity f (f i) at hh
    omega
  · intro h a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    have hf : f (L.pairing.mate i)=f i := by
      apply Prod.ext
      · exact h i
      · exact Subtype.ext (heq i)
    have hs : ({i,L.pairing.mate i}:Finset (Fin (2*m))) ⊆
        Finset.univ.filter (fun j=>f j=f i) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · have hj' := Finset.mem_singleton.mp hj
        subst j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf]
    have hn : i≠L.pairing.mate i := Ne.symm (L.pairing.no_fixed i)
    have hh := Finset.card_le_card hs
    simpa only [Finset.card_pair hn] using hh

end LeadingClosedWalk

/-- Color-compatible pairings have exactly the same finite set of surviving
walks as the original centered-moment condition. -/
def matchedLeadingWalkEquiv {N m k : ℕ} (c : Fin (2*m) → Fin k) :
    ↥(matchedLeadingWalks N c) ≃
      {L : LeadingClosedWalk (Fin N) m // ∀i,c (L.pairing.mate i)=c i} := by
  classical
  refine
    { toFun := fun w=>?_
      invFun := fun L=>?_
      left_inv := ?_
      right_inv := ?_ }
  · have hw := (Finset.mem_filter.mp w.property).2
    have hv : (@wordSupport (Fin N) (fun a b=>LinearOrder.toDecidableEq a b) _ w.val).card=m+1 := by
      convert hw.2.1 using 1 <;> congr 1 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
    let L : LeadingClosedWalk (Fin N) m := ⟨w.val,hw.1,hv,hw.2.2.1⟩
    exact ⟨L,(L.colored_singletonFree_iff c).mp hw.2.2.2⟩
  · refine ⟨L.val.walk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    refine ⟨L.val.singletonFree,?_,L.val.closed,
      (L.val.colored_singletonFree_iff c).mpr L.property⟩
    convert L.val.vertex_count using 1 <;> congr 1 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
  · intro w; rfl
  · intro L; apply Subtype.ext; apply LeadingClosedWalk.ext; rfl

/-- The full classification by a compatible pairing and an arbitrary injection
of its abstract vertices into the N labels. -/
def compatibleLeadingWalkEquiv {N m k : ℕ} (c : Fin (2*m) → Fin k) :
    (Σ P : {P : NoncrossingPairing (2*m) // ∀i,c (P.mate i)=c i},
      ↥P.val.vertexLabels ↪ Fin N) ≃
      {L : LeadingClosedWalk (Fin N) m // ∀i,c (L.pairing.mate i)=c i} := by
  classical
  let F : (Σ P : {P : NoncrossingPairing (2*m) // ∀i,c (P.mate i)=c i},
      ↥P.val.vertexLabels ↪ Fin N) →
      {L : LeadingClosedWalk (Fin N) m // ∀i,c (L.pairing.mate i)=c i} :=
    fun ⟨P,f⟩=>⟨LeadingClosedWalk.ofPairing P.val f,by
      rw [LeadingClosedWalk.pairing_ofPairing]; exact P.property⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨⟨P,hP⟩,f⟩ ⟨⟨Q,hQ⟩,g⟩ h
    have hwalk := congrArg Subtype.val h
    have hp := congrArg LeadingClosedWalk.pairing hwalk
    change (LeadingClosedWalk.ofPairing P f).pairing=
      (LeadingClosedWalk.ofPairing Q g).pairing at hp
    rw [LeadingClosedWalk.pairing_ofPairing,LeadingClosedWalk.pairing_ofPairing] at hp
    subst Q
    have hfg := LeadingClosedWalk.ofPairing_injective P hwalk
    subst g
    rfl
  · rintro ⟨L,hL⟩
    refine ⟨⟨⟨L.pairing,hL⟩,L.labels⟩,?_⟩
    apply Subtype.ext
    exact L.ofPairing_pairing_labels

/-- Exact finite-N enumeration. This formula includes N smaller than m+1:
the falling factorial, and hence the walk count, then vanishes. -/
theorem card_matchedLeadingWalks {N m k : ℕ} (c : Fin (2*m) → Fin k) :
    (matchedLeadingWalks N c).card = N.descFactorial (m+1) *
      Fintype.card {P : NoncrossingPairing (2*m) // ∀i,c (P.mate i)=c i} := by
  classical
  rw [← Fintype.card_coe]
  rw [Fintype.card_congr (matchedLeadingWalkEquiv c),
    ← Fintype.card_congr (compatibleLeadingWalkEquiv (N:=N) c),Fintype.card_sigma]
  have hc (P : NoncrossingPairing (2*m)) : Fintype.card ↥P.vertexLabels=m+1 := by
    rw [Fintype.card_coe,P.card_vertexLabels]
    have h := P.twice_card_openingSteps
    omega
  simp only [Fintype.card_embedding_eq,Fintype.card_fin,hc,
    Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul,mul_comm]

end PolynomialWigner
