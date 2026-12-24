import PolynomialWigner.FockMoments

/-! The noncrossing splitting recursion for actual Fock moments, including
its length bookkeeping, odd-moment vanishing, and uniqueness. -/
noncomputable section
namespace PolynomialWigner.Fock
variable {α : Type*} {k : ℕ}

/-- Every marked cut is exactly a prefix/letter/suffix decomposition. -/
theorem wordSplits_decomposition {w : List α} {t : List α × α × List α}
    (ht : t∈wordSplits w) : w=t.1++t.2.1::t.2.2 := by
  induction w generalizing t with
  | nil => simp [wordSplits] at ht
  | cons r w ih =>
    simp only [wordSplits,List.mem_cons,List.mem_map] at ht
    rcases ht with rfl | ⟨u,hu,rfl⟩
    · rfl
    · simp only [List.cons_append]
      rw [← ih hu]

theorem wordSplits_length {w : List α} {t : List α × α × List α}
    (ht : t∈wordSplits w) : t.1.length+t.2.2.length+1=w.length := by
  have h := congrArg List.length (wordSplits_decomposition ht)
  simp only [List.length_append,List.length_cons] at h
  omega

theorem wordSplits_prefix_length_lt {w : List α} {t : List α × α × List α}
    (ht : t∈wordSplits w) : t.1.length<w.length := by
  have h := wordSplits_length ht
  omega

theorem wordSplits_suffix_length_lt {w : List α} {t : List α × α × List α}
    (ht : t∈wordSplits w) : t.2.2.length<w.length := by
  have h := wordSplits_length ht
  omega

/-- Every odd mixed moment of the concrete semicircular Fock family vanishes. -/
theorem wordMoment_eq_zero_of_odd_length (w : List (Fin k)) (hodd : w.length%2=1) : wordMoment w=0 := by
  generalize hn : w.length=n at hodd
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => simp at hn; omega
    | cons r w =>
      rw [wordMoment_cons]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      split_ifs with hrt
      · have hl := wordSplits_length ht
        have hw : w.length+1=n := by simpa using hn
        have heither : t.1.length%2=1 ∨ t.2.2.length%2=1 := by omega
        rcases heither with hp | hs
        · rw [ih t.1.length (by omega) t.1 rfl hp,zero_mul]
        · rw [ih t.2.2.length (by omega) t.2.2 rfl hs,mul_zero]
      · rfl

/-- The splitting recursion uniquely determines all moments. Thus a genuine
limiting trace functional satisfying this recursion equals the actual Fock state. -/
theorem wordMoment_unique (m : List (Fin k) → ℂ) (hempty : m []=1)
    (hrec : ∀ r w, m (r::w)=((wordSplits w).map (fun t =>
      if r=t.2.1 then m t.1*m t.2.2 else 0)).sum) :
    ∀ w, m w=wordMoment w := by
  intro w
  generalize hn : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => simpa using hempty
    | cons r w =>
      rw [hrec,wordMoment_cons]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      have hl := wordSplits_length ht
      have hw : w.length+1=n := by simpa using hn
      rw [ih t.1.length (by omega) t.1 rfl,ih t.2.2.length (by omega) t.2.2 rfl]

end PolynomialWigner.Fock
