import PolynomialWigner.FluctuationResolventWords

/-! The simultaneous singleton-row expansion of a joint resolvent moment.
Only one factor at a time needs its correction term: telescoping avoids an
exponential enumeration of all subsets of atoms. Every surviving term gains
one effective degree, and the number of terms is bounded by the total length
of the words. -/
noncomputable section
open scoped BigOperators
set_option linter.unusedSectionVars false
namespace PolynomialWigner.FluctuationWord
variable {ι R : Type*} [DecidableEq ι]

structure Factor (ι : Type*) where
  root : ι
  word : List (Atom ι)
  mark : Bool := false
  deriving DecidableEq

def Factor.degree (f : Factor ι) : ℕ := max 1 (FluctuationWord.degree f.word)

def Factor.deleteExcept (a : ι) (f : Factor ι) : Factor ι :=
  if f.root=a then f else {f with word:=delete a f.word}

def Factor.correctionsExcept (a : ι) (f : Factor ι) : List (ℤ × Factor ι) :=
  if f.root=a then [] else (corrections a f.word).map (fun t=> (t.1,{f with word:=t.2}))

@[simp] theorem Factor.degree_deleteExcept (a : ι) (f : Factor ι) :
    (f.deleteExcept a).degree=f.degree := by
  unfold Factor.deleteExcept
  split_ifs <;> simp [Factor.degree]

@[simp] theorem Factor.root_deleteExcept (a : ι) (f : Factor ι) :
    (f.deleteExcept a).root=f.root := by unfold Factor.deleteExcept; split_ifs <;> rfl

@[simp] theorem Factor.length_deleteExcept (a : ι) (f : Factor ι) :
    (f.deleteExcept a).word.length=f.word.length := by
  unfold Factor.deleteExcept
  split_ifs <;> simp [delete]

theorem Factor.correctionsExcept_properties (a : ι) (f : Factor ι)
    (t : ℤ × Factor ι) (ht : t∈f.correctionsExcept a) :
    t.2.root=f.root ∧ f.degree+1≤t.2.degree ∧
      t.2.word.length≤f.word.length+4 ∧ (t.1=1 ∨ t.1= -1) := by
  unfold Factor.correctionsExcept at ht
  split_ifs at ht with h
  · simp at ht
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact ⟨rfl,corrections_effective_degree a f.word s hs,
      corrections_word_length a f.word s hs,corrections_sign a f.word s hs⟩

theorem Factor.correctionsExcept_length (a : ι) (f : Factor ι) :
    (f.correctionsExcept a).length≤f.word.length := by
  unfold Factor.correctionsExcept
  split_ifs <;> simp

def bundleDegree (fs : List (Factor ι)) : ℕ := (fs.map Factor.degree).sum
def bundleLength (fs : List (Factor ι)) : ℕ := (fs.map (fun f=>f.word.length)).sum
def deleteBundle (a : ι) (fs : List (Factor ι)) := fs.map (Factor.deleteExcept a)

def bundleCorrections (a : ι) : List (Factor ι) → List (ℤ × List (Factor ι))
  | [] => []
  | f::fs => ((f.correctionsExcept a).map (fun t=>(t.1,t.2::fs))) ++
      ((bundleCorrections a fs).map (fun t=>(t.1,f.deleteExcept a::t.2)))

@[simp] theorem bundleDegree_nil : bundleDegree ([] : List (Factor ι))=0 := rfl
@[simp] theorem bundleDegree_cons (f : Factor ι) (fs : List (Factor ι)) :
    bundleDegree (f::fs)=f.degree+bundleDegree fs := rfl
@[simp] theorem bundleLength_nil : bundleLength ([] : List (Factor ι))=0 := rfl
@[simp] theorem bundleLength_cons (f : Factor ι) (fs : List (Factor ι)) :
    bundleLength (f::fs)=f.word.length+bundleLength fs := rfl

@[simp] theorem bundleDegree_deleteBundle (a : ι) (fs : List (Factor ι)) :
    bundleDegree (deleteBundle a fs)=bundleDegree fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simpa [deleteBundle] using congrArg (f.degree+·) ih

/-- Exactly the original factor roots remain, in the original order. -/
theorem bundleCorrections_roots (a : ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈bundleCorrections a fs) :
    t.2.map Factor.root=fs.map Factor.root := by
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · simp only [List.map_cons,(f.correctionsExcept_properties a s hs).1]
    · simp only [List.map_cons,Factor.root_deleteExcept,ih s hs]

/-- Each non-base joint-moment term gains a power of the small parameter. -/
theorem bundleCorrections_degree (a : ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈bundleCorrections a fs) :
    bundleDegree fs+1≤bundleDegree t.2 := by
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · have h := (f.correctionsExcept_properties a s hs).2.1
      simp only [bundleDegree_cons]
      omega
    · have h := ih s hs
      simp only [bundleDegree_cons,Factor.degree_deleteExcept]
      omega

theorem bundleCorrections_length (a : ι) (fs : List (Factor ι)) :
    (bundleCorrections a fs).length≤bundleLength fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [bundleCorrections,List.length_append,List.length_map,bundleLength_cons]
    exact Nat.add_le_add (f.correctionsExcept_length a) ih

theorem bundleCorrections_word_length (a : ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈bundleCorrections a fs) :
    bundleLength t.2≤bundleLength fs+4 := by
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · have h := (f.correctionsExcept_properties a s hs).2.2.1
      simp only [bundleLength_cons]
      omega
    · have h := ih s hs
      simp only [bundleLength_cons,Factor.length_deleteExcept]
      omega

theorem bundleCorrections_sign (a : ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈bundleCorrections a fs) :
    t.1=1 ∨ t.1= -1 := by
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · exact (f.correctionsExcept_properties a s hs).2.2.2
    · exact ih s hs

def evalBundle [Monoid R] (v : Factor ι → R) (fs : List (Factor ι)) : R :=
  (fs.map v).prod

@[simp] theorem evalBundle_nil [Monoid R] (v : Factor ι → R) : evalBundle v []=1 := rfl
@[simp] theorem evalBundle_cons [Monoid R] (v : Factor ι → R)
    (f : Factor ι) (fs : List (Factor ι)) :
    evalBundle v (f::fs)=v f*evalBundle v fs := rfl

/-- Exact simultaneous row expansion of a product of centered factors.
The distinguished row's own factor is left untouched. -/
theorem evalBundle_delete_add_corrections [Ring R] (v : Factor ι → R)
    (a : ι) (fs : List (Factor ι))
    (hv : ∀f∈fs,v f = v (f.deleteExcept a)+
      ((f.correctionsExcept a).map (fun t=>(t.1:R)*v t.2)).sum) :
    evalBundle v fs = evalBundle v (deleteBundle a fs)+
      ((bundleCorrections a fs).map (fun t=>(t.1:R)*evalBundle v t.2)).sum := by
  induction fs with
  | nil => simp [deleteBundle,bundleCorrections]
  | cons f fs ih =>
    have hf := hv f (by simp)
    have ht := ih (fun g hg=>hv g (List.mem_cons_of_mem _ hg))
    have hleft : (((f.correctionsExcept a).map (fun t=>(t.1,t.2::fs))).map
        (fun t=>(t.1:R)*evalBundle v t.2)).sum =
        ((f.correctionsExcept a).map (fun t=>(t.1:R)*v t.2)).sum*evalBundle v fs := by
      rw [List.map_map,←List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply,evalBundle_cons,mul_assoc]
    have hright : (((bundleCorrections a fs).map (fun t=>(t.1,f.deleteExcept a::t.2))).map
        (fun t=>(t.1:R)*evalBundle v t.2)).sum =
        v (f.deleteExcept a)*((bundleCorrections a fs).map
          (fun t=>(t.1:R)*evalBundle v t.2)).sum := by
      rw [List.map_map,←List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply,evalBundle_cons]
      rw [←mul_assoc,(Int.cast_commute t.1 (v (f.deleteExcept a))).eq,mul_assoc]
    simp only [bundleCorrections,List.map_append,List.sum_append,
      deleteBundle,List.map_cons,evalBundle_cons]
    rw [hleft,hright,hf]
    change _ = v (f.deleteExcept a)*evalBundle v (deleteBundle a fs)+_
    rw [ht]
    noncomm_ring

/-- Every atom has valid minor indices and involves only previously exposed
rows together with its factor's own root. -/
def SupportedBundle (U : Finset ι) (fs : List (Factor ι)) : Prop :=
  ∀f∈fs,∀b∈f.word,b.Valid ∧ b.Supported U f.root

theorem supportedBundle_corrections (U : Finset ι) (a : ι) (fs : List (Factor ι))
    (hfs : SupportedBundle U fs) (ha : a∉U)
    (t : ℤ × List (Factor ι)) (ht : t∈bundleCorrections a fs) :
    SupportedBundle (insert a U) t.2 := by
  have hdelete (f : Factor ι) (hf : f∈fs) :
      ∀b∈(f.deleteExcept a).word,b.Valid ∧ b.Supported (insert a U) (f.deleteExcept a).root := by
    unfold Factor.deleteExcept
    split_ifs with hfa
    · intro b hb
      obtain ⟨hv,hs⟩ := hfs f hf b hb
      exact ⟨hv,b.supported_mono _ (Finset.subset_insert _ _) hs⟩
    · intro b hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      obtain ⟨hv,hs⟩ := hfs f hf c hc
      have hfr := c.fresh_of_supported U f.root a hs (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hfa,ha⟩)
      exact ⟨c.delete_valid a hv hfr,c.delete_supported U f.root a hs⟩
  have hcorr (f : Factor ι) (hf : f∈fs) (s : ℤ × Factor ι)
      (hs : s∈f.correctionsExcept a) :
      ∀b∈s.2.word,b.Valid ∧ b.Supported (insert a U) s.2.root := by
    unfold Factor.correctionsExcept at hs
    split_ifs at hs with hfa
    · simp at hs
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
      have hv : ∀b∈f.word,b.Valid := fun b hb=>(hfs f hf b hb).1
      have hsp : ∀b∈f.word,b.Supported U f.root := fun b hb=>(hfs f hf b hb).2
      have hfr : Fresh a f.word := fun b hb=>b.fresh_of_supported U f.root a (hsp b hb)
        (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hfa,ha⟩)
      intro b hb
      exact ⟨corrections_valid a f.word hv hfr u hu b hb,
        corrections_supported U f.root a f.word hsp u hu b hb⟩
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · intro g hg b hb
      rcases List.mem_cons.mp hg with rfl|hg
      · exact hcorr f (by simp) s hs b hb
      · obtain ⟨hv,hsp⟩ := hfs g (List.mem_cons_of_mem _ hg) b hb
        exact ⟨hv,b.supported_mono _ (Finset.subset_insert _ _) hsp⟩
    · intro g hg b hb
      rcases List.mem_cons.mp hg with rfl|hg
      · exact hdelete f (by simp) b hb
      · exact ih (fun f hf=>hfs f (List.mem_cons_of_mem _ hf))
          s hs (fun f hf=>hdelete f (List.mem_cons_of_mem _ hf))
          (fun f hf=>hcorr f (List.mem_cons_of_mem _ hf)) g hg b hb

end PolynomialWigner.FluctuationWord
