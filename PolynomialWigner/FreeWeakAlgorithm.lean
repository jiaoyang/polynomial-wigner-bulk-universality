import PolynomialWigner.FreeCentralizerLeadingWord

/-! The two-term weak algorithm for the literal free polynomial algebra.
The reduction is constructed by deleting a fixed prefix from word coefficients;
its existence is proved from a common right multiple, rather than assumed as a
division property. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Delete a fixed word prefix from every coefficient of a free polynomial. -/
def freePrefixQuotient (p : NCPolynomial k) (u : List (Fin k)) : NCPolynomial k :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (Finsupp.comapDomain (fun v : List (Fin k) => u++v) (freeCoefficients p)
      (fun _ _ _ _ h => List.append_cancel_left h))

@[simp] theorem freeCoefficients_prefixQuotient (p : NCPolynomial k)
    (u v : List (Fin k)) :
    freeCoefficients (freePrefixQuotient p u) v=freeCoefficients p (u++v) := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm _)) v=_
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem freeDegree_prefixQuotient_le (p : NCPolynomial k) (u : List (Fin k)) :
    freeDegree (freePrefixQuotient p u)≤freeDegree p-u.length := by
  apply Finset.sup_le
  intro v hv
  have hv' : freeCoefficients p (u++v)≠0 := by
    simpa only [freeCoefficients_prefixQuotient] using Finsupp.mem_support_iff.mp hv
  have h := length_le_freeDegree_of_mem_support p (u++v)
    (Finsupp.mem_support_iff.mpr hv')
  simp only [List.length_append] at h
  omega

/-- Equality of common right multiples forces the top coefficient slices to
have rank one. This is the word-level division step. -/
theorem common_right_multiple_top_slice (a b x y : NCPolynomial k)
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) (hdeg : freeDegree b≤freeDegree a)
    (β u : List (Fin k)) (hβ : β.length=freeDegree b)
    (hu : u.length=freeDegree a) :
    freeCoefficients a u*freeCoefficients b β=
      freeCoefficients b (u.take (freeDegree b))*
        freeCoefficients a (β++u.drop (freeDegree b)) := by
  obtain ⟨v,hv,hvlen⟩ := exists_top_word x hx
  have hd : freeDegree a+freeDegree x=freeDegree b+freeDegree y := by
    rw [←freeDegree_mul a x ha hx,←freeDegree_mul b y hb hy,hrel]
  have htake : (u.take (freeDegree b)).length=freeDegree b := by
    simp only [List.length_take,hu,Nat.min_eq_left hdeg]
  have hdrop : (u.drop (freeDegree b)).length+v.length=freeDegree y := by
    simp only [List.length_drop,hu,hvlen]
    omega
  have hβdrop : (β++u.drop (freeDegree b)).length=freeDegree a := by
    simp only [List.length_append,List.length_drop,hβ,hu]
    omega
  have h₁ := congrArg (fun p => freeCoefficients p (u++v)) hrel
  dsimp only at h₁
  rw [freeCoefficients_mul_top a x u v hu hvlen] at h₁
  have hw : u++v=u.take (freeDegree b)++(u.drop (freeDegree b)++v) := by
    rw [←List.append_assoc,List.take_append_drop]
  rw [hw,freeCoefficients_mul_top b y _ _ htake (by simpa using hdrop)] at h₁
  have h₂ := congrArg (fun p => freeCoefficients p ((β++u.drop (freeDegree b))++v)) hrel
  dsimp only at h₂
  rw [freeCoefficients_mul_top a x _ v hβdrop hvlen,List.append_assoc,
    freeCoefficients_mul_top b y _ _ hβ (by simpa using hdrop)] at h₂
  apply mul_right_cancel₀ hv
  calc
    _ = (freeCoefficients a u*freeCoefficients x v)*freeCoefficients b β := by ring
    _ = (freeCoefficients b (u.take (freeDegree b))*
        freeCoefficients y (u.drop (freeDegree b)++v))*freeCoefficients b β := by rw [h₁]
    _ = freeCoefficients b (u.take (freeDegree b))*
        (freeCoefficients b β*freeCoefficients y (u.drop (freeDegree b)++v)) := by ring
    _ = _ := by rw [←h₂]; ring

theorem freeCoefficients_mul_at_degree_bounds (p q : NCPolynomial k)
    (u v : List (Fin k)) (hp : freeDegree p≤u.length) (hq : freeDegree q≤v.length) :
    freeCoefficients (p*q) (u++v)=freeCoefficients p u*freeCoefficients q v := by
  classical
  rw [freeCoefficients_mul,Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b hb hne
      simp only [List.append_right_inj]
      exact if_neg hne
    · intro hv
      simp [Finsupp.not_mem_support_iff.mp hv]
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro he
    have haL := length_le_freeDegree_of_mem_support p a ha
    have hbL := length_le_freeDegree_of_mem_support q b hb
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    exact hne (List.append_inj_left he (by omega))
  · intro hu
    simp [Finsupp.not_mem_support_iff.mp hu]

theorem freeDegree_smul_le (p : NCPolynomial k) (z : ℂ) :
    freeDegree (z•p)≤freeDegree p := by
  apply Finset.sup_le
  intro w hw
  have hh : freeCoefficients p w≠0 := by
    intro hz
    apply Finsupp.mem_support_iff.mp hw
    change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (z•p)) w=0
    rw [map_smul]
    change z*freeCoefficients p w=0
    rw [hz,mul_zero]
  exact length_le_freeDegree_of_mem_support p w (Finsupp.mem_support_iff.mpr hh)

/-- The actual two-term weak algorithm: a common nonzero right multiple
allows the polynomial of larger degree to be reduced by a right multiple of
the smaller one. The quotient is a concrete finite free polynomial. -/
theorem freePolynomial_two_term_reduction (a b x y : NCPolynomial k)
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) (hdeg : freeDegree b≤freeDegree a) :
    ∃c : NCPolynomial k, freeDegree c≤freeDegree a-freeDegree b ∧
      (a-b*c=0 ∨ freeDegree (a-b*c)<freeDegree a) := by
  obtain ⟨β,hβ,hβlen⟩ := exists_top_word b hb
  let c := (freeCoefficients b β)⁻¹•freePrefixQuotient a β
  have hc : freeDegree c≤freeDegree a-freeDegree b :=
    (freeDegree_smul_le _ _).trans (by simpa only [hβlen] using freeDegree_prefixQuotient_le a β)
  have hcc (u : List (Fin k)) :
      freeCoefficients c u=(freeCoefficients b β)⁻¹*freeCoefficients a (β++u) := by
    change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      ((freeCoefficients b β)⁻¹•freePrefixQuotient a β)) u=_
    rw [map_smul]
    change (freeCoefficients b β)⁻¹*freeCoefficients (freePrefixQuotient a β) u=_
    rw [freeCoefficients_prefixQuotient]
  have htop (u : List (Fin k)) (hu : u.length=freeDegree a) :
      freeCoefficients (b*c) u=freeCoefficients a u := by
    have hu' : u=u.take (freeDegree b)++u.drop (freeDegree b) := (List.take_append_drop _ _).symm
    have hp : freeDegree b≤(u.take (freeDegree b)).length := by simp [hu,hdeg]
    have hq : freeDegree c≤(u.drop (freeDegree b)).length := by simpa [hu] using hc
    have he := freeCoefficients_mul_at_degree_bounds b c _ _ hp hq
    rw [←hu',hcc] at he
    rw [he]
    have hs := common_right_multiple_top_slice a b x y ha hb hx hy hrel hdeg β u hβlen hu
    apply mul_right_cancel₀ hβ
    calc
      _ = freeCoefficients b (u.take (freeDegree b))*freeCoefficients a (β++u.drop (freeDegree b)) := by field_simp
      _ = _ := hs.symm
  refine ⟨c,hc,?_⟩
  by_cases hz : a-b*c=0
  · exact Or.inl hz
  right
  have hprod : freeDegree (b*c)≤freeDegree a := (freeDegree_mul_le b c).trans (by omega)
  have hrem : freeDegree (a-b*c)≤freeDegree a := by
    simpa only [one_smul,max_eq_left hprod] using freeDegree_sub_smul_le a (b*c) 1
  apply lt_of_le_of_ne hrem
  intro heq
  obtain ⟨u,hu,hlen⟩ := exists_top_word (a-b*c) hz
  apply hu
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (a-b*c)) u=0
  rw [map_sub,Finsupp.sub_apply]
  change freeCoefficients a u-freeCoefficients (b*c) u=0
  rw [htop u (hlen.trans heq),sub_self]

end PolynomialWigner
