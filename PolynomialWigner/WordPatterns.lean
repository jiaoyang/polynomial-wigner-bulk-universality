import PolynomialWigner.WalkRelabeling
import Mathlib.Data.Fintype.CardEmbedding

/-! Exact canonical equality patterns of finite words. Every pattern fiber
is equivalent to the injections of its distinct vertex labels. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

variable {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]

def wordPattern (w : Fin n → α) (i : Fin n) : Fin n :=
  (Finset.univ.filter (fun j=>w j=w i)).min'
    (by exact ⟨i,by simp⟩)

theorem wordPattern_spec (w : Fin n → α) (i : Fin n) :
    w (wordPattern w i)=w i := by
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j=>w j=w i)) (by exact ⟨i,by simp⟩))).2

theorem wordPattern_eq_iff (w : Fin n → α) (i j : Fin n) :
    wordPattern w i=wordPattern w j ↔ w i=w j := by
  constructor
  · intro h
    rw [←wordPattern_spec w i,←wordPattern_spec w j,h]
  · intro h
    unfold wordPattern
    simp only [h]

theorem wordPattern_comp (f : α → β) (hf : Function.Injective f) (w : Fin n → α) :
    wordPattern (fun i=>f (w i))=wordPattern w := by
  funext i
  unfold wordPattern
  have he : (Finset.univ.filter (fun j=>f (w j)=f (w i)))=
      Finset.univ.filter (fun j=>w j=w i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hf.eq_iff]
  simp only [he]

theorem wordPattern_idempotent (w : Fin n → α) :
    wordPattern (wordPattern w)=wordPattern w := by
  funext i
  change (Finset.univ.filter (fun j=>wordPattern w j=wordPattern w i)).min' _ = wordPattern w i
  have he : (Finset.univ.filter (fun j=>wordPattern w j=wordPattern w i))=
      Finset.univ.filter (fun j=>w j=w i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,wordPattern_eq_iff]
  change _ = (Finset.univ.filter (fun j=>w j=w i)).min' _
  congr 1

theorem wordPattern_fixed (w : Fin n → α) (i : Fin n) :
    wordPattern w (wordPattern w i)=wordPattern w i :=
  (wordPattern_eq_iff w _ _).mpr (wordPattern_spec w i)

def patternVertex (s : Fin n → Fin n) (i : Fin n) : ↥(wordSupport s) :=
  ⟨s i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem pattern_fixed_of_mem (s : Fin n → Fin n) (hs : wordPattern s=s)
    (u : ↥(wordSupport s)) : s u.val=u.val := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp u.property
  rw [←hi,←hs]
  exact wordPattern_fixed s i

theorem wordPattern_patternVertex (s : Fin n → Fin n) :
    wordPattern (patternVertex s)=wordPattern s := by
  have h := wordPattern_comp Subtype.val Subtype.val_injective (patternVertex s)
  exact h.symm

/-- Relabeling the distinct vertices of a canonical pattern produces exactly
one word in its pattern fiber. -/
def patternEmbeddingToWord (s : Fin n → Fin n) (hs : wordPattern s=s)
    (f : ↥(wordSupport s) ↪ α) : {w : Fin n → α // wordPattern w=s} :=
  ⟨fun i=>f (patternVertex s i),by
    rw [wordPattern_comp f f.injective,wordPattern_patternVertex,hs]⟩

/-- Read the ambient label at each canonical first-occurrence position. -/
def patternWordToEmbedding (s : Fin n → Fin n) (hs : wordPattern s=s)
    (w : {w : Fin n → α // wordPattern w=s}) : ↥(wordSupport s) ↪ α where
  toFun u := w.val u.val
  inj' := by
    intro u v huv
    apply Subtype.ext
    have h := (wordPattern_eq_iff w.val u.val v.val).mpr huv
    rw [w.property,pattern_fixed_of_mem s hs u,pattern_fixed_of_mem s hs v] at h
    exact h

def patternFiberEquiv (s : Fin n → Fin n) (hs : wordPattern s=s) :
    {w : Fin n → α // wordPattern w=s} ≃ (↥(wordSupport s) ↪ α) where
  toFun := patternWordToEmbedding s hs
  invFun := patternEmbeddingToWord s hs
  left_inv w := by
    apply Subtype.ext
    funext i
    change w.val (s i)=w.val i
    have h := wordPattern_spec w.val i
    simpa only [w.property] using h
  right_inv f := by
    apply Function.Embedding.ext
    intro u
    change f (patternVertex s u.val)=f u
    congr 1
    apply Subtype.ext
    exact pattern_fixed_of_mem s hs u

/-- The number of ambient labelings is exactly a falling factorial. -/
theorem card_pattern_fiber [Fintype α] (s : Fin n → Fin n) (hs : wordPattern s=s) :
    Fintype.card {w : Fin n → α // wordPattern w=s} =
      (Fintype.card α).descFactorial (wordSupport s).card := by
  rw [Fintype.card_congr (patternFiberEquiv (α:=α) s hs),Fintype.card_embedding_eq]
  simp

end PolynomialWigner
