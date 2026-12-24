import PolynomialWigner.FluctuationIteratedExpansion
import PolynomialWigner.FluctuationLabelCounting

/-! Structural invariants of the words generated from inverse diagonal
blocks. A factor of degree zero remains a single inverse diagonal block;
all correction factors contain at least two off-diagonal blocks. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FluctuationWord
variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

def PrimitiveAtZero (f : Factor ι) : Prop :=
  degree f.word=0 → ∃S,f.word=[Atom.inverse S f.root]

theorem primitiveAtZero_deleteExcept (a : ι) (f : Factor ι) (hf : PrimitiveAtZero f) :
    PrimitiveAtZero (f.deleteExcept a) := by
  unfold Factor.deleteExcept
  split_ifs with h
  · exact hf
  · intro hz
    obtain ⟨S,hS⟩ := hf (by simpa using hz)
    exact ⟨insert a S,by simp [hS,delete,Atom.delete]⟩

theorem primitiveAtZero_correctionsExcept (a : ι) (f : Factor ι)
    (t : ℤ × Factor ι) (ht : t∈f.correctionsExcept a) : PrimitiveAtZero t.2 := by
  intro hz
  have hd := (f.correctionsExcept_properties a t ht).2.1
  simp only [Factor.degree,hz,max_eq_left (by omega : 0≤1)] at hd
  omega

def PrimitiveBundle (fs : List (Factor ι)) : Prop := ∀f∈fs,PrimitiveAtZero f

theorem primitiveBundle_corrections (a : ι) (fs : List (Factor ι))
    (hfs : PrimitiveBundle fs) (t : ℤ × List (Factor ι))
    (ht : t∈bundleCorrections a fs) : PrimitiveBundle t.2 := by
  induction fs generalizing t with
  | nil => simp [bundleCorrections] at ht
  | cons f fs ih =>
    simp only [bundleCorrections,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨s,hs,rfl⟩|⟨s,hs,rfl⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact primitiveAtZero_correctionsExcept a f s hs
      · exact hfs g (List.mem_cons_of_mem _ hg)
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|hg
      · exact primitiveAtZero_deleteExcept a f (hfs f (by simp))
      · exact ih (fun f hf=>hfs f (List.mem_cons_of_mem _ hf)) s hs g hg

theorem primitiveBundle_iterateCorrections (as : List ι) (fs : List (Factor ι))
    (hfs : PrimitiveBundle fs) (t : ℤ × List (Factor ι))
    (ht : t∈iterateCorrections as fs) : PrimitiveBundle t.2 := by
  induction as generalizing fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    exact hfs
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    exact ih u.2 (primitiveBundle_corrections a fs hfs u hu) v hv

def initialFactor (i : ι) (b : Bool) : Factor ι :=
  {root:=i,word:=[Atom.inverse ∅ i],mark:=b}

def initialBundle {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) : List (Factor ι) :=
  List.ofFn (fun j=>initialFactor (f j) (ε j))

@[simp] theorem initialBundle_length {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) :
    (initialBundle f ε).length=n := by simp [initialBundle]

@[simp] theorem initialBundle_degree {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) :
    bundleDegree (initialBundle f ε)=n := by
  simp [bundleDegree,initialBundle,List.map_ofFn,List.sum_ofFn,Factor.degree,initialFactor,
    degree,Atom.degree]

@[simp] theorem initialBundle_word_length {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) :
    bundleLength (initialBundle f ε)=n := by
  simp [bundleLength,initialBundle,List.map_ofFn,List.sum_ofFn,initialFactor]

theorem initialBundle_supported {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) :
    SupportedBundle ∅ (initialBundle f ε) := by
  intro g hg b hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  simp only [initialFactor,List.mem_singleton] at hb
  subst b
  simp [initialFactor,Atom.Valid,Atom.Supported]

theorem initialBundle_primitive {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) :
    PrimitiveBundle (initialBundle f ε) := by
  intro g hg _
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
  exact ⟨∅,rfl⟩

theorem list_count_eq_indicator_sum (l : List ι) (a : ι) :
    l.count a=(l.map (fun b=>if b=a then (1:ℕ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons b l ih => by_cases h : b=a <;> simp [List.count_cons,h,ih,Nat.add_comm]

/-- The singleton labels counted in the moment combinatorics are exactly
the singleton roots needed by the conditional cancellation identity. -/
theorem initialBundle_root_count {n : ℕ} (f : Fin n → ι) (ε : Fin n → Bool) (a : ι) :
    ((initialBundle f ε).map Factor.root).count a=wordMultiplicity f a := by
  rw [list_count_eq_indicator_sum]
  simp [initialBundle,List.map_ofFn,List.sum_ofFn,initialFactor,wordMultiplicity,
    Finset.sum_boole]

end PolynomialWigner.FluctuationWord
