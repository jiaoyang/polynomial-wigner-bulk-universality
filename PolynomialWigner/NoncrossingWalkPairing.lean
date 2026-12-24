import PolynomialWigner.TreeWalkSeparation

/-! The genuine fixed-point-free noncrossing pairing extracted from every
leading closed Wigner walk. -/
noncomputable section
namespace PolynomialWigner

/-- A noncrossing perfect matching of a linearly ordered finite set. -/
structure NoncrossingPairing (n : ℕ) where
  mate : Fin n → Fin n
  involutive : Function.Involutive mate
  no_fixed : ∀i,mate i≠i
  noncrossing : ∀i j,i.val<j.val→j.val<(mate i).val→(mate i).val<(mate j).val→False

@[ext] theorem NoncrossingPairing.ext {n : ℕ} {P Q : NoncrossingPairing n}
    (h : P.mate=Q.mate) : P=Q := by cases P; cases Q; cases h; rfl

instance {n : ℕ} : Finite (NoncrossingPairing n) :=
  Finite.of_injective NoncrossingPairing.mate (fun _ _=>NoncrossingPairing.ext)
noncomputable instance {n : ℕ} : Fintype (NoncrossingPairing n) := Fintype.ofFinite _

variable {α : Type*} [LinearOrder α]

/-- The partner is the unique other occurrence of the same unordered edge. -/
def leadingWalkMate {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) (i : Fin (2*m)) : Fin (2*m) :=
  Classical.choose (leading_walk_unique_partner w hg hv i).exists

theorem leadingWalkMate_ne {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) (i : Fin (2*m)) :
    leadingWalkMate w hg hv i≠i :=
  (Classical.choose_spec (leading_walk_unique_partner w hg hv i).exists).1

theorem leadingWalkMate_edge {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) (i : Fin (2*m)) :
    orderedEdge (w (leadingWalkMate w hg hv i).castSucc) (w (leadingWalkMate w hg hv i).succ)=
      orderedEdge (w i.castSucc) (w i.succ) :=
  (Classical.choose_spec (leading_walk_unique_partner w hg hv i).exists).2

theorem leadingWalkMate_unique {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) (i j : Fin (2*m))
    (hji : j≠i)
    (he : orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ)) :
    j=leadingWalkMate w hg hv i :=
  (leading_walk_unique_partner w hg hv i).unique ⟨hji,he⟩
    ⟨leadingWalkMate_ne w hg hv i,leadingWalkMate_edge w hg hv i⟩

/-- Pairing the paired step returns the original step. -/
theorem leadingWalkMate_involutive {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1) :
    Function.Involutive (leadingWalkMate w hg hv) := by
  intro i
  exact (leadingWalkMate_unique w hg hv (leadingWalkMate w hg hv i) i
    (leadingWalkMate_ne w hg hv i).symm (leadingWalkMate_edge w hg hv i).symm).symm

/-- A leading closed walk determines an actual finite noncrossing perfect
matching, independent of its concrete vertex labels. -/
def leadingWalkPairing {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (hc : w 0=w (Fin.last (2*m))) : NoncrossingPairing (2*m) where
  mate := leadingWalkMate w hg hv
  involutive := leadingWalkMate_involutive w hg hv
  no_fixed := leadingWalkMate_ne w hg hv
  noncrossing := fun i j hij hjq hql=>leading_walk_noncrossing w hg hv hc
    i j (leadingWalkMate w hg hv i) (leadingWalkMate w hg hv j) hij hjq hql
      (leadingWalkMate_edge w hg hv i) (leadingWalkMate_edge w hg hv j)

/-- Equality of unordered edges gives precisely the two endpoint matchings. -/
theorem orderedEdge_eq_iff {a b c d : α} :
    orderedEdge a b=orderedEdge c d ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    rcases le_total a b with h | h <;> rcases le_total c d with g | g
    · exact Or.inl ⟨by simpa only [orderedEdge,min_eq_left h,min_eq_left g] using h₁,
        by simpa only [orderedEdge,max_eq_right h,max_eq_right g] using h₂⟩
    · exact Or.inr ⟨by simpa only [orderedEdge,min_eq_left h,min_eq_right g] using h₁,
        by simpa only [orderedEdge,max_eq_right h,max_eq_left g] using h₂⟩
    · exact Or.inr ⟨by simpa only [orderedEdge,max_eq_left h,max_eq_right g] using h₂,
        by simpa only [orderedEdge,min_eq_right h,min_eq_left g] using h₁⟩
    · exact Or.inl ⟨by simpa only [orderedEdge,max_eq_left h,max_eq_left g] using h₂,
        by simpa only [orderedEdge,min_eq_right h,min_eq_right g] using h₁⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [orderedEdge,min_comm,max_comm]


/-- The partner traversal reverses the endpoints, as required by the
matrix-index contraction for a free semicircular pair. -/
theorem leadingWalkMate_reverses_endpoints {m : ℕ} (w : Fin (2*m+1) → α)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (hc : w 0=w (Fin.last (2*m))) (i : Fin (2*m)) :
    w (leadingWalkMate w hg hv i).castSucc=w i.succ ∧
      w (leadingWalkMate w hg hv i).succ=w i.castSucc := by
  let q := leadingWalkMate w hg hv i
  have he := leadingWalkMate_edge w hg hv i
  obtain ⟨hp,hs⟩ := leading_walk_oriented_multiplicity w hg hv hc
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rcases orderedEdge_eq_iff.mp he with heq | heq
  · exfalso
    have hneq : q≠i := leadingWalkMate_ne w hg hv i
    by_cases hlt : w i.succ<w i.castSucc
    · let s := (Finset.univ.filter (fun j : Fin (2*m)=>
        orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ))).filter
          (fun j=>decide (w j.succ<w j.castSucc)=true)
      have hsc : s.card≤1 := hs.le
      have hi : i∈s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,
        hlt,decide_true,decide_false,and_self]
      have hq : q∈s := by simp only [q,s,Finset.mem_filter,Finset.mem_univ,true_and,
        he,heq.1,heq.2,hlt,decide_true,and_self]
      exact hneq (Finset.card_le_one.mp hsc q hq i hi)
    · let s := (Finset.univ.filter (fun j : Fin (2*m)=>
        orderedEdge (w j.castSucc) (w j.succ)=orderedEdge (w i.castSucc) (w i.succ))).filter
          (fun j=>decide (w j.succ<w j.castSucc)=false)
      have hsc : s.card≤1 := hp.le
      have hi : i∈s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and,
        hlt,decide_true,decide_false,and_self]
      have hq : q∈s := by simp only [q,s,Finset.mem_filter,Finset.mem_univ,true_and,
        he,heq.1,heq.2,hlt,decide_false,and_self]
      exact hneq (Finset.card_le_one.mp hsc q hq i hi)
  · exact heq

end PolynomialWigner
