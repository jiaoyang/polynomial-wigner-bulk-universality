import PolynomialWigner.WalkRelabeling
import PolynomialWigner.LeadingWalkDiscovery

/-! The inverse label map for leading closed walks. The labels are truly
injective, and the walk is recovered from its noncrossing pairing and labels. -/
noncomputable section
namespace PolynomialWigner
variable {α : Type*} [LinearOrder α]

structure LeadingClosedWalk (α : Type*) [LinearOrder α] (m : ℕ) where
  walk : Fin (2*m+1) → α
  singletonFree : SingletonFreeWalk walk
  vertex_count : (wordSupport walk).card=m+1
  closed : walk 0=walk (Fin.last (2*m))

@[ext] theorem LeadingClosedWalk.ext {m : ℕ} {L K : LeadingClosedWalk α m}
    (h : L.walk=K.walk) : L=K := by cases L; cases K; cases h; rfl

instance {m : ℕ} [Finite α] : Finite (LeadingClosedWalk α m) :=
  Finite.of_injective LeadingClosedWalk.walk (fun _ _=>LeadingClosedWalk.ext)
noncomputable instance {m : ℕ} [Finite α] : Fintype (LeadingClosedWalk α m) := Fintype.ofFinite _

namespace LeadingClosedWalk
variable {m : ℕ} (L : LeadingClosedWalk α m)

def pairing : NoncrossingPairing (2*m) :=
  leadingWalkPairing L.walk L.singletonFree L.vertex_count L.closed

/-- Every non-root abstract label is new at its position. -/
theorem label_fresh (v : ↥L.pairing.vertexLabels) (hv : 0 < v.val.val)
    (j : Fin (2*m+1)) (hj : j.val < v.val.val) : L.walk j≠L.walk v.val := by
  have hmem := v.property
  change v.val∈insert 0 (L.pairing.openingSteps.image Fin.succ) at hmem
  rcases Finset.mem_insert.mp hmem with h | h
  · rw [h] at hv
    simp at hv
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    have ho := (Finset.mem_filter.mp hi).2
    change i.val < (leadingWalkMate L.walk L.singletonFree L.vertex_count i).val at ho
    have hji : j.val ≤ i.val := by rw [← he] at hj; simpa only [Fin.val_succ,Nat.lt_succ_iff] using hj
    rw [← he]
    exact leading_walk_opening_fresh L.walk L.singletonFree L.vertex_count i ho j hji

/-- The concrete labels of the abstract vertices form an injection. -/
def labels : ↥L.pairing.vertexLabels ↪ α where
  toFun v := L.walk v.val
  inj' := by
    intro a b hab
    apply Subtype.ext
    apply Fin.ext
    rcases lt_trichotomy a.val.val b.val.val with h | h | h
    · exact ((L.label_fresh b (by omega) a.val h) hab).elim
    · exact h
    · exact ((L.label_fresh a (by omega) b.val h) hab.symm).elim

/-- A leading walk is exactly its canonical pairing walk with the recovered
injective labels. -/
theorem labels_vertex (j : Fin (2*m+1)) : L.labels (L.pairing.vertex j)=L.walk j := by
  change L.walk (L.pairing.canonicalWalk j)=L.walk j
  generalize hj : j.val=t
  induction t using Nat.strong_induction_on generalizing j with
  | h t ih =>
    revert hj
    refine Fin.cases ?_ (fun i=>?_) j
    · intro hj
      congr 1
      apply Fin.ext
      exact L.pairing.vertexNat_zero
    · intro hj
      by_cases ho : i.val < (L.pairing.mate i).val
      · rw [L.pairing.canonicalWalk_succ_open i ho]
      · have hne : (L.pairing.mate i).val≠i.val := fun he=>L.pairing.no_fixed i (Fin.ext he)
        have hc : (L.pairing.mate i).val < i.val := by omega
        have he : L.pairing.canonicalWalk i.succ=
            L.pairing.canonicalWalk (L.pairing.mate i).castSucc := by
          apply Fin.ext
          exact L.pairing.vertexNat_succ_close i hc
        rw [he]
        have hival : i.val+1=t := by simpa only [Fin.val_succ] using hj
        rw [ih (L.pairing.mate i).val (by omega) (L.pairing.mate i).castSucc rfl]
        exact (leadingWalkMate_reverses_endpoints L.walk L.singletonFree L.vertex_count L.closed i).1

/-- An arbitrary injection of the canonical abstract vertices yields a
leading closed walk on the concrete labels. -/
def ofPairing (P : NoncrossingPairing (2*m)) (f : ↥P.vertexLabels ↪ α) : LeadingClosedWalk α m where
  walk j := f (P.vertex j)
  singletonFree := (singletonFreeWalk_comp_iff f f.injective P.vertex).mpr P.vertex_singletonFree
  vertex_count := by
    rw [card_wordSupport_comp f f.injective P.vertex]
    convert P.vertex_support_card using 1 <;> congr 1 <;> ext v <;> simp only [wordSupport,Finset.mem_image]
  closed := congrArg f P.vertex_closed

/-- Extracting the edge matching of a relabeled canonical walk returns the
original matching. -/
theorem pairing_ofPairing (P : NoncrossingPairing (2*m)) (f : ↥P.vertexLabels ↪ α) :
    (ofPairing P f).pairing=P := by
  apply NoncrossingPairing.ext
  funext i
  change leadingWalkMate (ofPairing P f).walk (ofPairing P f).singletonFree
    (ofPairing P f).vertex_count i=P.mate i
  symm
  apply leadingWalkMate_unique
  · exact P.no_fixed i
  · obtain ⟨h₁,h₂⟩ := P.vertex_pair_reversed i
    change orderedEdge (f (P.vertex (P.mate i).castSucc)) (f (P.vertex (P.mate i).succ))=
      orderedEdge (f (P.vertex i.castSucc)) (f (P.vertex i.succ))
    rw [h₁,h₂]
    simp only [orderedEdge,min_comm,max_comm]

/-- Recovery of a walk from its extracted pairing and its injective labels. -/
theorem ofPairing_pairing_labels : ofPairing L.pairing L.labels=L := by
  apply LeadingClosedWalk.ext
  funext j
  exact L.labels_vertex j


/-- Distinct injections give distinct concrete walks. -/
theorem ofPairing_injective (P : NoncrossingPairing (2*m)) :
    Function.Injective (ofPairing (α:=α) P) := by
  intro f g h
  apply Function.Embedding.ext
  intro v
  have hh := congrArg (fun L : LeadingClosedWalk α m=>L.walk v.val) h
  simpa only [ofPairing,P.vertex_label_fixed v] using hh

/-- The exact fiber bijection: each noncrossing pairing has precisely one
leading walk for each injection of its m+1 abstract vertices. -/
def pairingFiberEquiv (P : NoncrossingPairing (2*m)) :
    (↥P.vertexLabels ↪ α) ≃ {K : LeadingClosedWalk α m // K.pairing=P} :=
  Equiv.ofBijective (fun f=>⟨ofPairing P f,pairing_ofPairing P f⟩) (by
    constructor
    · intro f g h
      exact ofPairing_injective P (congrArg Subtype.val h)
    · rintro ⟨K,hK⟩
      subst P
      exact ⟨K.labels,Subtype.ext K.ofPairing_pairing_labels⟩)

end LeadingClosedWalk
end PolynomialWigner
