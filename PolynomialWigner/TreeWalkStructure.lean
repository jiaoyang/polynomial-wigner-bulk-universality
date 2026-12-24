import PolynomialWigner.LeadingWalkContributions

/-! Structural facts about the surviving maximal-vertex walks. Their graph
has no loops, every unordered edge occurs twice, and every first edge visit
discovers a new vertex. These facts are derived from the vertex count. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {α : Type*} [LinearOrder α]

/-- Equality in the connected-walk vertex bound is inherited by every
one-step prefix; a new last edge must introduce a new vertex. -/
theorem maximal_walk_prefix {n : ℕ} (w : Fin (n+2) → α)
    (hmax : (wordSupport w).card=(walkEdges w).card+1) :
    let v : Fin (n+1) → α := fun j => w j.castSucc
    (wordSupport v).card=(walkEdges v).card+1 ∧
      (orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1)))∉walkEdges v →
        w (Fin.last (n+1))∉wordSupport v) := by
  let v : Fin (n+1) → α := fun j => w j.castSucc
  let a := w (Fin.last (n+1))
  let e := orderedEdge (w (Fin.last n).castSucc) a
  have hv := walk_vertex_card_le_edge_card_add_one v
  rw [wordSupport_last,walkEdges_last] at hmax
  change (insert a (wordSupport v)).card=(insert e (walkEdges v)).card+1 at hmax
  change (wordSupport v).card=(walkEdges v).card+1 ∧ (e∉walkEdges v → a∉wordSupport v)
  by_cases ha : a∈wordSupport v
  · rw [Finset.insert_eq_of_mem ha] at hmax
    have he : e∈walkEdges v := by
      by_contra he
      rw [Finset.card_insert_of_not_mem he] at hmax
      omega
    rw [Finset.insert_eq_of_mem he] at hmax
    exact ⟨hmax,fun hn => (hn he).elim⟩
  · have he : e∉walkEdges v := by
      intro he
      obtain ⟨h₁,h₂⟩ := walkEdges_endpoints v he
      rcases le_total (w (Fin.last n).castSucc) a with h | h
      · exact ha (by simpa only [e,orderedEdge,max_eq_right h] using h₂)
      · exact ha (by simpa only [e,orderedEdge,min_eq_right h] using h₁)
    rw [Finset.card_insert_of_not_mem ha,Finset.card_insert_of_not_mem he] at hmax
    exact ⟨by omega,fun _ => ha⟩

/-- Equality in the vertex bound rules out all diagonal edges. -/
theorem maximal_walk_loopfree {n : ℕ} (w : Fin (n+1) → α)
    (hmax : (wordSupport w).card=(walkEdges w).card+1) :
    ∀e∈walkEdges w,e.1≠e.2 := by
  induction n with
  | zero => simp [walkEdges]
  | succ n ih =>
    obtain ⟨hprefix,hnew⟩ := maximal_walk_prefix w hmax
    intro e he
    rw [walkEdges_last] at he
    rcases Finset.mem_insert.mp he with rfl | he
    · let v : Fin (n+1) → α := fun j => w j.castSucc
      by_cases hp : orderedEdge (w (Fin.last n).castSucc) (w (Fin.last (n+1)))∈walkEdges v
      · exact ih v hprefix _ hp
      · have hn := hnew hp
        have hprev : w (Fin.last n).castSucc∈wordSupport v :=
          Finset.mem_image.mpr ⟨Fin.last n,Finset.mem_univ _,rfl⟩
        have hne : w (Fin.last n).castSucc≠w (Fin.last (n+1)) :=
          fun heq => hn (heq ▸ hprev)
        rcases lt_or_gt_of_ne hne with hl | hl
        · simpa only [orderedEdge,min_eq_left hl.le,max_eq_right hl.le] using hne
        · simpa only [orderedEdge,min_eq_right hl.le,max_eq_left hl.le] using hne.symm
    · exact ih _ hprefix e he

/-- A leading length-2m walk has exactly m distinct edges. -/
theorem leading_walk_edge_count {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) :
    (walkEdges w).card=m := by
  have he := twice_wordSupport_card_le
    (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) hg
  change 2*(walkEdges w).card≤2*m at he
  have hc := walk_vertex_card_le_edge_card_add_one w
  omega

/-- Every edge of a leading walk occurs exactly twice. -/
theorem leading_walk_edge_multiplicity {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) :
    ∀e∈walkEdges w,
      wordMultiplicity (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e=2 := by
  have hcard := leading_walk_edge_count w hg hv
  have hsum := sum_wordMultiplicity
    (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ))
  change (∑e∈walkEdges w,wordMultiplicity
    (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e)=2*m at hsum
  intro e he
  have hle := hg e he
  by_contra hn
  have hlt : 2<wordMultiplicity
      (fun j : Fin (2*m) => orderedEdge (w j.castSucc) (w j.succ)) e := by omega
  have hstrict := Finset.sum_lt_sum hg ⟨e,he,hlt⟩
  rw [hsum] at hstrict
  simp only [Finset.sum_const,nsmul_eq_mul] at hstrict
  norm_cast at hstrict
  omega

/-- The leading graph is loop-free as a consequence, including for real
Wigner inputs whose diagonal variance is arbitrary. -/
theorem leading_walk_loopfree {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) :
    ∀e∈walkEdges w,e.1≠e.2 :=
  maximal_walk_loopfree w (by rw [hv,leading_walk_edge_count w hg hv])

end PolynomialWigner
