import PolynomialWigner.PairingVertex

/-! The canonical walk of every noncrossing pairing is genuinely leading:
each edge occurs precisely twice and it visits one vertex per opening plus
the root. -/
noncomputable section
namespace PolynomialWigner
namespace NoncrossingPairing
variable {n : ℕ} (P : NoncrossingPairing n)

def openingOf (i : Fin n) : Fin n := if i.val < (P.mate i).val then i else P.mate i

theorem openingOf_open (i : Fin n) :
    (P.openingOf i).val < (P.mate (P.openingOf i)).val := by
  by_cases hi : i.val < (P.mate i).val
  · simpa only [openingOf,hi,↓reduceIte] using hi
  · have hne : (P.mate i).val≠i.val := fun he=>P.no_fixed i (Fin.ext he)
    simp only [openingOf,hi,↓reduceIte,P.involutive i]
    omega

theorem openingOf_eq_iff (i j : Fin n) :
    P.openingOf i=P.openingOf j ↔ i=j ∨ i=P.mate j := by
  constructor
  · intro he
    unfold openingOf at he
    split_ifs at he with hi hj
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr ((P.involutive i).symm.trans (congrArg P.mate he))
    · exact Or.inl (P.involutive.injective he)
  · rintro (rfl | rfl)
    · rfl
    · unfold openingOf
      rw [P.involutive j]
      by_cases hi : j.val < (P.mate j).val
      · simp only [hi,not_lt.mpr hi.le,↓reduceIte]
      · have hne : j.val≠(P.mate j).val := fun he=>P.no_fixed j (Fin.ext he.symm)
        have hlo : (P.mate j).val < j.val := by omega
        simp only [hi,hlo,↓reduceIte]

/-- The finite canonical vertex labels as an ordinary ordered walk. -/
def canonicalWalk : Fin (n+1) → Fin (n+1) := fun j=>(P.vertex j).val

theorem canonicalWalk_succ_open (i : Fin n) (hi : i.val < (P.mate i).val) :
    P.canonicalWalk i.succ=i.succ := Fin.ext (P.vertexNat_succ_open i hi)

theorem canonicalWalk_castSucc_le (i : Fin n) : P.canonicalWalk i.castSucc ≤ i.castSucc :=
  Fin.le_def.mpr (P.vertexNat_le i.val)

theorem canonical_edge_mate (i : Fin n) :
    orderedEdge (P.canonicalWalk (P.mate i).castSucc) (P.canonicalWalk (P.mate i).succ)=
      orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ) := by
  obtain ⟨h₁,h₂⟩ := P.vertex_pair_reversed i
  have hh₁ := congrArg Subtype.val h₁
  have hh₂ := congrArg Subtype.val h₂
  dsimp only [canonicalWalk]
  rw [hh₁,hh₂]
  simp only [orderedEdge,min_comm,max_comm]

/-- A canonical edge remembers its unique opening position in its maximal
vertex label. This prevents additional edge coincidences. -/
theorem canonical_edge_max_open (i : Fin n) (hi : i.val < (P.mate i).val) :
    (orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ)).2=i.succ := by
  have hle : P.canonicalWalk i.castSucc ≤ i.succ :=
    (P.canonicalWalk_castSucc_le i).trans (Fin.le_def.mpr (Nat.le_succ _))
  rw [P.canonicalWalk_succ_open i hi]
  exact max_eq_right hle

theorem canonical_edge_max (i : Fin n) :
    (orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ)).2=(P.openingOf i).succ := by
  by_cases hi : i.val < (P.mate i).val
  · simpa only [openingOf,hi,↓reduceIte] using P.canonical_edge_max_open i hi
  · have ho := P.openingOf_open i
    simp only [openingOf,hi,↓reduceIte] at ho ⊢
    rw [← P.canonical_edge_mate i]
    exact P.canonical_edge_max_open (P.mate i) ho

/-- The only occurrences of an edge are the two positions of its pair. -/
theorem canonical_edge_eq_iff (i j : Fin n) :
    orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ)=
      orderedEdge (P.canonicalWalk j.castSucc) (P.canonicalWalk j.succ) ↔
      i=j ∨ i=P.mate j := by
  constructor
  · intro he
    have hh := congrArg Prod.snd he
    rw [P.canonical_edge_max i,P.canonical_edge_max j] at hh
    exact (P.openingOf_eq_iff i j).mp (Fin.succ_injective n hh)
  · rintro (rfl | rfl)
    · rfl
    · exact P.canonical_edge_mate j

theorem canonical_edge_multiplicity (i : Fin n) :
    wordMultiplicity (fun j : Fin n=>orderedEdge (P.canonicalWalk j.castSucc)
      (P.canonicalWalk j.succ))
      (orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ))=2 := by
  have he : Finset.univ.filter (fun j : Fin n=>orderedEdge (P.canonicalWalk j.castSucc)
      (P.canonicalWalk j.succ)=orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ))=
      {i,P.mate i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,P.canonical_edge_eq_iff,
      Finset.mem_insert,Finset.mem_singleton]
  rw [wordMultiplicity,he,Finset.card_pair (P.no_fixed i).symm]

theorem canonicalWalk_singletonFree : SingletonFreeWalk P.canonicalWalk := by
  intro e he
  have he' : ∃i : Fin n,orderedEdge (P.canonicalWalk i.castSucc) (P.canonicalWalk i.succ)=e := by
    simpa only [walkEdges,Finset.mem_image,Finset.mem_univ,true_and] using he
  obtain ⟨i,rfl⟩ := he'
  have hh := P.canonical_edge_multiplicity i
  convert hh.ge using 1 <;> unfold wordMultiplicity <;> congr 2

theorem canonicalWalk_support : wordSupport P.canonicalWalk=P.vertexLabels := by
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    exact hj ▸ (P.vertex j).property
  · intro hv
    obtain ⟨j,hj⟩ := P.vertex_surjective ⟨v,hv⟩
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hj⟩

theorem canonicalWalk_closed : P.canonicalWalk 0=P.canonicalWalk (Fin.last n) :=
  congrArg Subtype.val P.vertex_closed

/-- A length-2m pairing yields exactly m+1 distinct canonical vertices. -/
theorem canonicalWalk_vertex_count {m : ℕ} (P : NoncrossingPairing (2*m)) :
    (wordSupport P.canonicalWalk).card=m+1 := by
  rw [P.canonicalWalk_support,P.card_vertexLabels]
  have hc := P.twice_card_openingSteps
  omega

end NoncrossingPairing
end PolynomialWigner
