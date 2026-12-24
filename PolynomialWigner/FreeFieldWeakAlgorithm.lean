import PolynomialWigner.FreePolynomialBezout

/-! The two-generator free-algebra algorithm over every coefficient field.
This field-uniform version supplies the persistence under rational-function
scalar extension required in the strong DFL argument. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FreeField
variable {F : Type*} [Field F] {k : ℕ}

def freeCoefficients (p : FreeAlgebra F (Fin k)) : List (Fin k) →₀ F :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid p

def freeDegree (p : FreeAlgebra F (Fin k)) : ℕ :=
  (freeCoefficients p).support.sup List.length

theorem freeCoefficients_eq_zero_of_degree_lt (p : FreeAlgebra F (Fin k))
    (w : List (Fin k)) (hw : freeDegree p<w.length) : freeCoefficients p w=0 := by
  by_contra hn
  have hle : w.length≤freeDegree p := Finset.le_sup (Finsupp.mem_support_iff.mpr hn)
  omega

theorem freeCoefficients_mul (p q : FreeAlgebra F (Fin k)) (w : List (Fin k)) :
    freeCoefficients (p*q) w = ∑ u ∈ (freeCoefficients p).support,
      ∑ v ∈ (freeCoefficients q).support,
        if u ++ v = w then freeCoefficients p u * freeCoefficients q v else 0 := by
  classical
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p*q)) w = _
  rw [map_mul, MonoidAlgebra.mul_apply]
  simp only [Finsupp.sum, freeCoefficients]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  congr 1

theorem length_le_freeDegree_of_mem_support (p : FreeAlgebra F (Fin k)) (w : List (Fin k))
    (hw : w ∈ (freeCoefficients p).support) : w.length ≤ freeDegree p := Finset.le_sup hw

/-- No cancellation can lower the concatenated top-degree coefficient: the
only possible split has the prescribed two top lengths. -/
theorem freeCoefficients_mul_top (p q : FreeAlgebra F (Fin k)) (u v : List (Fin k))
    (hu : u.length = freeDegree p) (hv : v.length = freeDegree q) :
    freeCoefficients (p*q) (u++v) = freeCoefficients p u * freeCoefficients q v := by
  classical
  rw [freeCoefficients_mul]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro b hb hne
      simp only [List.append_right_inj]
      exact if_neg hne
    · intro hv'
      simp [Finsupp.not_mem_support_iff.mp hv']
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro he
    have haL := length_le_freeDegree_of_mem_support p a ha
    have hbL := length_le_freeDegree_of_mem_support q b hb
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    have hl : a.length = u.length := by omega
    exact hne (List.append_inj_left he hl)
  · intro hu'
    simp [Finsupp.not_mem_support_iff.mp hu']

theorem freeDegree_mul_le (p q : FreeAlgebra F (Fin k)) : freeDegree (p*q) ≤ freeDegree p + freeDegree q := by
  classical
  apply Finset.sup_le
  intro w hw
  by_contra hlt
  have hz : freeCoefficients (p*q) w = 0 := by
    rw [freeCoefficients_mul]
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    apply if_neg
    intro he
    have huL := length_le_freeDegree_of_mem_support p u hu
    have hvL := length_le_freeDegree_of_mem_support q v hv
    have hlen := congrArg List.length he
    simp only [List.length_append] at hlen
    omega
  exact (Finsupp.mem_support_iff.mp hw) hz

theorem exists_top_word (p : FreeAlgebra F (Fin k)) (hp : p ≠ 0) :
    ∃ w : List (Fin k), freeCoefficients p w ≠ 0 ∧ w.length = freeDegree p := by
  have hf : freeCoefficients p ≠ 0 := by
    intro he
    apply hp
    exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := F) (X := Fin k)).injective
      (he.trans (map_zero _).symm)
  have hs : (freeCoefficients p).support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  obtain ⟨w,hw,he⟩ := (freeCoefficients p).support.exists_mem_eq_sup hs List.length
  exact ⟨w,Finsupp.mem_support_iff.mp hw,he.symm⟩

/-- Exact degree additivity in the actual noncommutative polynomial algebra. -/
theorem freeDegree_mul (p q : FreeAlgebra F (Fin k)) (hp : p ≠ 0) (hq : q ≠ 0) :
    freeDegree (p*q) = freeDegree p + freeDegree q := by
  apply le_antisymm (freeDegree_mul_le p q)
  obtain ⟨u,hu,huL⟩ := exists_top_word p hp
  obtain ⟨v,hv,hvL⟩ := exists_top_word q hq
  have hh : freeCoefficients (p*q) (u++v) ≠ 0 := by
    rw [freeCoefficients_mul_top p q u v huL hvL]
    exact mul_ne_zero hu hv
  simpa only [List.length_append, huL, hvL] using
    length_le_freeDegree_of_mem_support (p*q) (u++v) (Finsupp.mem_support_iff.mpr hh)

lemma freeCoefficients_sub_smul (q r : FreeAlgebra F (Fin k)) (z : F) (w : List (Fin k)) :
    freeCoefficients (q-z•r) w=freeCoefficients q w-z*freeCoefficients r w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (_-_)) w=_
  simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  rfl

lemma freeDegree_sub_smul_le (q r : FreeAlgebra F (Fin k)) (z : F) :
    freeDegree (q-z•r)≤max (freeDegree q) (freeDegree r) := by
  apply Finset.sup_le
  intro w hw
  by_contra hle
  have hq : freeDegree q<w.length := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_not_ge hle)
  have hr : freeDegree r<w.length := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge hle)
  apply Finsupp.mem_support_iff.mp hw
  rw [freeCoefficients_sub_smul,freeCoefficients_eq_zero_of_degree_lt q w hq,
    freeCoefficients_eq_zero_of_degree_lt r w hr]
  simp

/-- Delete a fixed word prefix from every coefficient of a free polynomial. -/
def freePrefixQuotient (p : FreeAlgebra F (Fin k)) (u : List (Fin k)) : FreeAlgebra F (Fin k) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (Finsupp.comapDomain (fun v : List (Fin k) => u++v) (freeCoefficients p)
      (fun _ _ _ _ h => List.append_cancel_left h))

@[simp] theorem freeCoefficients_prefixQuotient (p : FreeAlgebra F (Fin k))
    (u v : List (Fin k)) :
    freeCoefficients (freePrefixQuotient p u) v=freeCoefficients p (u++v) := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm _)) v=_
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem freeDegree_prefixQuotient_le (p : FreeAlgebra F (Fin k)) (u : List (Fin k)) :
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
theorem common_right_multiple_top_slice (a b x y : FreeAlgebra F (Fin k))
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

theorem freeCoefficients_mul_at_degree_bounds (p q : FreeAlgebra F (Fin k))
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

theorem freeDegree_smul_le (p : FreeAlgebra F (Fin k)) (z : F) :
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
theorem freePolynomial_two_term_reduction (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) (hdeg : freeDegree b≤freeDegree a) :
    ∃c : FreeAlgebra F (Fin k), freeDegree c≤freeDegree a-freeDegree b ∧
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

/-- A common nonzero right multiple permits division with a strictly smaller
remainder. Unlike commutative polynomial division, the common-multiple
hypothesis is essential here. -/
theorem freePolynomial_right_dependent_division (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) :
    ∃c r : FreeAlgebra F (Fin k), a=b*c+r ∧ (r=0 ∨ freeDegree r<freeDegree b) := by
  induction hn : freeDegree a using Nat.strong_induction_on generalizing a y with
  | h n ih =>
    by_cases hdeg : freeDegree a<freeDegree b
    · exact ⟨0,a,by simp,Or.inr hdeg⟩
    obtain ⟨c,hc,hred⟩ := freePolynomial_two_term_reduction a b x y ha hb hx hy hrel
      (Nat.le_of_not_gt hdeg)
    rcases hred with hz|hred
    · exact ⟨c,0,by simpa using sub_eq_zero.mp hz,Or.inl rfl⟩
    by_cases hz : a-b*c=0
    · exact ⟨c,0,by simpa using sub_eq_zero.mp hz,Or.inl rfl⟩
    have hnew : (a-b*c)*x=b*(y-c*x) := by
      rw [sub_mul,hrel,mul_sub,mul_assoc]
    have hy' : y-c*x≠0 := by
      intro hzero
      have hh := mul_ne_zero hz hx
      apply hh
      rw [hnew,hzero,mul_zero]
    obtain ⟨d,r,he,hr⟩ := ih (freeDegree (a-b*c)) (by omega)
      (a-b*c) (y-c*x) hz hy' hnew rfl
    refine ⟨c+d,r,?_,hr⟩
    rw [mul_add]
    exact (sub_eq_iff_eq_add.mp he).trans (by abel)

/-- Explicit Bézout data for a right ideal generated by two polynomials. -/
def FreeRightBezout (a b : FreeAlgebra F (Fin k)) : Prop :=
  ∃d u v a' b' : FreeAlgebra F (Fin k),
    d≠0 ∧ d=a*u+b*v ∧ a=d*a' ∧ b=d*b'

theorem FreeRightBezout.symm {a b : FreeAlgebra F (Fin k)} (h : FreeRightBezout a b) :
    FreeRightBezout b a := by
  obtain ⟨d,u,v,a',b',hd,he,ha,hb⟩ := h
  exact ⟨d,v,u,b',a',hd,he.trans (add_comm _ _),hb,ha⟩

/-- Every pair with a common nonzero right multiple generates a principal
right ideal. The result includes explicit polynomial coefficients for both
containments, not merely an existence assertion about an ideal. -/
theorem freePolynomial_right_bezout (a b x y : FreeAlgebra F (Fin k))
    (ha : a≠0) (hb : b≠0) (hx : x≠0) (hy : y≠0)
    (hrel : a*x=b*y) : FreeRightBezout a b := by
  induction hn : freeDegree b using Nat.strong_induction_on generalizing a b x y with
  | h n ih =>
    obtain ⟨c,r,he,hr⟩ := freePolynomial_right_dependent_division a b x y ha hb hx hy hrel
    rcases hr with hr|hr
    · subst r
      refine ⟨b,0,1,c,1,hb,by simp,?_,by simp⟩
      simpa using he
    by_cases hz : r=0
    · subst r
      refine ⟨b,0,1,c,1,hb,by simp,?_,by simp⟩
      simpa using he
    have hnew : b*(y-c*x)=r*x := by
      calc
        _ = b*y-(b*c)*x := by noncomm_ring
        _ = a*x-(b*c)*x := by rw [hrel]
        _ = r*x := by rw [he]; noncomm_ring
    have hy' : y-c*x≠0 := by
      intro hzero
      have hh := mul_ne_zero hz hx
      apply hh
      rw [←hnew,hzero,mul_zero]
    obtain ⟨d,u,v,b',r',hd,hdu,hb',hr'⟩ :=
      ih (freeDegree r) (by omega) b r (y-c*x) x hb hz hy' hx hnew rfl
    refine ⟨d,v,u-c*v,b'*c+r',b',hd,?_,?_,hb'⟩
    · rw [hdu,he]
      noncomm_ring
    · rw [he,hb',hr']
      noncomm_ring


end PolynomialWigner.FreeField
