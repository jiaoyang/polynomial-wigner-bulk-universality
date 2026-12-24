import PolynomialWigner.FluctuationFactorExpansion

/-! Iterating the exact finite expansion at singleton labels. No limit or
infinite formal series is used: after `r` deletions each surviving term has
gained `r` effective off-diagonal degrees, and its coefficient is still ±1. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FluctuationWord
variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

def iterateCorrections : List ι → List (Factor ι) → List (ℤ × List (Factor ι))
  | [],fs => [(1,fs)]
  | a::as,fs => (bundleCorrections a fs).flatMap
      (fun t=>(iterateCorrections as t.2).map (fun u=>(t.1*u.1,u.2)))

theorem iterateCorrections_roots (as : List ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈iterateCorrections as fs) :
    t.2.map Factor.root=fs.map Factor.root := by
  induction as generalizing fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    rfl
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    exact (ih u.2 v hv).trans (bundleCorrections_roots a fs u hu)

theorem iterateCorrections_degree (as : List ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈iterateCorrections as fs) :
    bundleDegree fs+as.length≤bundleDegree t.2 := by
  induction as generalizing fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    simp
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    have h₁ := ih u.2 v hv
    have h₂ := bundleCorrections_degree a fs u hu
    simp only [List.length_cons]
    omega

theorem iterateCorrections_word_length (as : List ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈iterateCorrections as fs) :
    bundleLength t.2≤bundleLength fs+4*as.length := by
  induction as generalizing fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    simp
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    have h₁ := ih u.2 v hv
    have h₂ := bundleCorrections_word_length a fs u hu
    simp only [List.length_cons]
    omega

theorem iterateCorrections_sign (as : List ι) (fs : List (Factor ι))
    (t : ℤ × List (Factor ι)) (ht : t∈iterateCorrections as fs) :
    t.1=1 ∨ t.1= -1 := by
  induction as generalizing fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    exact Or.inl rfl
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    rcases bundleCorrections_sign a fs u hu with h|h <;>
      rcases ih u.2 v hv with h'|h' <;> simp [h,h']

/-- A bound depending only on the original moment length and the number of
singleton labels, never on the ambient matrix dimension. -/
theorem iterateCorrections_count (as : List ι) (fs : List (Factor ι)) (L : ℕ)
    (hL : bundleLength fs+4*as.length≤L) :
    (iterateCorrections as fs).length≤L^as.length := by
  induction as generalizing fs with
  | nil => simp [iterateCorrections]
  | cons a as ih =>
    simp only [iterateCorrections,List.length_flatMap,List.map_map]
    calc
      _ ≤ ((bundleCorrections a fs).map (fun _=>L^as.length)).sum := by
        apply List.sum_le_sum
        intro t ht
        simp only [Function.comp_apply,List.length_map]
        apply ih
        have hlen := bundleCorrections_word_length a fs t ht
        simp only [List.length_cons] at hL
        omega
      _ = (bundleCorrections a fs).length*L^as.length := by simp
      _ ≤ L*L^as.length := Nat.mul_le_mul_right _
        ((bundleCorrections_length a fs).trans (by omega))
      _ = L^(a::as).length := by simp [pow_succ,Nat.mul_comm]

theorem iterateCorrections_supported (U : Finset ι) (as : List ι)
    (fs : List (Factor ι)) (hfs : SupportedBundle U fs)
    (ha : ∀a∈as,a∉U) (hn : as.Nodup)
    (t : ℤ × List (Factor ι)) (ht : t∈iterateCorrections as fs) :
    SupportedBundle (U∪as.toFinset) t.2 := by
  induction as generalizing U fs t with
  | nil =>
    simp only [iterateCorrections,List.mem_singleton] at ht
    subst t
    simpa using hfs
  | cons a as ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := by
      simpa only [iterateCorrections,List.mem_flatMap,List.mem_map] using ht
    have hnext := supportedBundle_corrections U a fs hfs (ha a (by simp)) u hu
    have hrest : ∀b∈as,b∉insert a U := by
      intro b hb
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>hn.not_mem (h ▸ hb),ha b (List.mem_cons_of_mem _ hb)⟩
    have h := ih (insert a U) u.2 hnext hrest hn.of_cons v hv
    simpa only [List.toFinset_cons,Finset.insert_union,Finset.union_insert] using h

/-- Iterate the exact centered expectation identity. The local premise is
the finite row expansion with its single fully independent term removed;
the conclusion records every remaining signed term explicitly. -/
theorem expectation_iterateCorrections (E : List (Factor ι) → ℂ)
    (hstep : ∀(U : Finset ι) fs a, SupportedBundle U fs → a∉U →
      (fs.map Factor.root).count a=1 →
      E fs=((bundleCorrections a fs).map (fun t=>(t.1:ℂ)*E t.2)).sum)
    (U : Finset ι) (as : List ι) (fs : List (Factor ι))
    (hfs : SupportedBundle U fs) (ha : ∀a∈as,a∉U) (hn : as.Nodup)
    (hlone : ∀a∈as,(fs.map Factor.root).count a=1) :
    E fs=((iterateCorrections as fs).map (fun t=>(t.1:ℂ)*E t.2)).sum := by
  induction as generalizing U fs with
  | nil => simp [iterateCorrections]
  | cons a as ih =>
    rw [hstep U fs a hfs (ha a (by simp)) (hlone a (by simp))]
    simp only [iterateCorrections,List.flatMap,List.map_flatten,List.map_map,List.sum_flatten]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    have hnext := supportedBundle_corrections U a fs hfs (ha a (by simp)) t ht
    have hrest : ∀b∈as,b∉insert a U := by
      intro b hb
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>hn.not_mem (h ▸ hb),ha b (List.mem_cons_of_mem _ hb)⟩
    have hlone' : ∀b∈as,(t.2.map Factor.root).count b=1 := by
      intro b hb
      rw [bundleCorrections_roots a fs t ht]
      exact hlone b (List.mem_cons_of_mem _ hb)
    have he := ih (insert a U) t.2 hnext hrest hn.of_cons hlone'
    simp only [Function.comp_apply,Int.cast_mul]
    rw [he,←List.sum_map_mul_left]
    simp only [List.map_map,Function.comp_apply,Int.cast_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply,Int.cast_mul]
    exact (mul_assoc (t.1:ℂ) (u.1:ℂ) (E u.2)).symm

end PolynomialWigner.FluctuationWord
