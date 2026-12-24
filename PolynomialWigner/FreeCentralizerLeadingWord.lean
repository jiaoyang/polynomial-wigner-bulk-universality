import PolynomialWigner.FreeLeadingCoefficient

/-! Leading-word foundations for Bergman's centralizer theorem. These lemmas
prove the one-dimensional graded-piece property directly in the literal free
algebra; they do not postulate a polynomial generator for the centralizer. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

def freeLeadingWord (p : NCPolynomial k) : ShortlexWord k :=
  AddMonoidAlgebra.supDegree id (freeShortlexEquiv p)

lemma freeShortlexEquiv_apply (p : NCPolynomial k) (w : ShortlexWord k) :
    freeShortlexEquiv p w=freeCoefficients p (shortlexWordList w) := rfl

lemma freeLeadingCoeff_eq_coefficient (p : NCPolynomial k) :
    freeLeadingCoeff p=freeCoefficients p (shortlexWordList (freeLeadingWord p)) := by
  unfold freeLeadingCoeff AddMonoidAlgebra.leadingCoeff
  rw [show Function.invFun (id : ShortlexWord k→ShortlexWord k)=id from
    funext (Function.leftInverse_invFun Function.injective_id)]
  rfl

lemma freeLeadingWord_mem_support (p : NCPolynomial k) (hp : p≠0) :
    shortlexWordList (freeLeadingWord p)∈(freeCoefficients p).support := by
  rw [Finsupp.mem_support_iff,←freeLeadingCoeff_eq_coefficient]
  exact (freeLeadingCoeff_ne_zero p).mpr hp

lemma shortlexWord_length_mono : Monotone (fun w : ShortlexWord k =>(shortlexWordList w).length) := by
  intro a b hab
  rcases lt_or_eq_of_le hab with hab|rfl
  · rcases List.shortlex_def.mp ((shortlexWord_lt_iff _ _).mp hab) with h|h
    · exact h.le
    · exact h.1.le
  · exact le_rfl

lemma freeLeadingWord_length (p : NCPolynomial k) :
    (shortlexWordList (freeLeadingWord p)).length=freeDegree p := by
  by_cases hp : p=0
  · subst p
    simp only [freeLeadingWord,map_zero,AddMonoidAlgebra.supDegree_zero]
    change 0=freeDegree 0
    simp
  apply le_antisymm
  · exact length_le_freeDegree_of_mem_support p _ (freeLeadingWord_mem_support p hp)
  · apply Finset.sup_le
    intro w hw
    apply shortlexWord_length_mono (a:=show ShortlexWord k from w)
    have hm : (show ShortlexWord k from w)∈(freeShortlexEquiv p).support := by
      rw [Finsupp.mem_support_iff,freeShortlexEquiv_apply]
      exact Finsupp.mem_support_iff.mp hw
    exact Finset.le_sup (f:=id) hm

lemma freeLeadingWord_mul (p q : NCPolynomial k) (hp : p≠0) (hq : q≠0) :
    freeLeadingWord (p*q)=freeLeadingWord p+freeLeadingWord q := by
  unfold freeLeadingWord
  rw [map_mul]
  apply AddMonoidAlgebra.supDegree_mul Function.injective_id (by intros; rfl)
  · exact mul_ne_zero ((freeLeadingCoeff_ne_zero p).mpr hp) ((freeLeadingCoeff_ne_zero q).mpr hq)
  · exact (map_ne_zero_iff freeShortlexEquiv freeShortlexEquiv.injective).mpr hp
  · exact (map_ne_zero_iff freeShortlexEquiv freeShortlexEquiv.injective).mpr hq

lemma freeLeadingWord_smul (p : NCPolynomial k) (z : ℂ) (hz : z≠0) :
    freeLeadingWord (z•p)=freeLeadingWord p := by
  unfold freeLeadingWord
  rw [map_smul]
  change (z•freeShortlexEquiv p).support.sup id=(freeShortlexEquiv p).support.sup id
  rw [Finsupp.support_smul_eq hz]

/-- Leading words of commuting nonzero polynomials commute as literal words. -/
lemma freeLeadingWord_commute (p q : NCPolynomial k) (hp : p≠0) (hq : q≠0)
    (hc : p*q=q*p) :
    shortlexWordList (freeLeadingWord p)++shortlexWordList (freeLeadingWord q)=
      shortlexWordList (freeLeadingWord q)++shortlexWordList (freeLeadingWord p) := by
  have h := congrArg freeLeadingWord hc
  rw [freeLeadingWord_mul p q hp hq,freeLeadingWord_mul q p hq hp] at h
  exact h

private lemma freeMonoid_pow_length {α : Type*} (w : FreeMonoid α) (n : ℕ) :
    (FreeMonoid.toList (w^n)).length=n*(FreeMonoid.toList w).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change ((FreeMonoid.toList (w^n))++FreeMonoid.toList w).length=_
    rw [List.length_append,ih]
    ring

/-- A word commuting with a fixed nonempty word is determined by its length.
The proof reads it as a prefix of a sufficiently long power of that word. -/
lemma commuting_words_eq_of_length_eq {α : Type*} (w u v : List α) (hw : w≠[])
    (hu : u++w=w++u) (hv : v++w=w++v) (hlen : u.length=v.length) : u=v := by
  let W : FreeMonoid α := w
  let U : FreeMonoid α := u
  let V : FreeMonoid α := v
  have hU : Commute U W := hu
  have hV : Commute V W := hv
  have hlenW : 1≤w.length := List.length_pos_iff.mpr hw
  have hpow : u.length≤(FreeMonoid.toList (W^u.length)).length := by
    rw [freeMonoid_pow_length]
    change u.length≤u.length*w.length
    exact Nat.le_mul_of_pos_right _ hlenW
  have hu' := congrArg (fun a : FreeMonoid α =>(FreeMonoid.toList a).take u.length)
    (hU.pow_right u.length).eq
  have hv' := congrArg (fun a : FreeMonoid α =>(FreeMonoid.toList a).take u.length)
    (hV.pow_right u.length).eq
  change (u++FreeMonoid.toList (W^u.length)).take u.length=
    (FreeMonoid.toList (W^u.length)++u).take u.length at hu'
  change (v++FreeMonoid.toList (W^u.length)).take u.length=
    (FreeMonoid.toList (W^u.length)++v).take u.length at hv'
  rw [List.take_left,List.take_append_of_le_length hpow] at hu'
  rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length hpow,
    List.take_of_length_le (by omega)] at hv'
  exact hu'.trans hv'.symm

/-- Inside the centralizer of a nonconstant free polynomial, nonzero
polynomials of equal ordinary degree have the same leading word. -/
theorem centralizer_freeLeadingWord_eq (p q r : NCPolynomial k) (hp : Nonconstant p)
    (hq : q≠0) (hr : r≠0) (hpq : p*q=q*p) (hpr : p*r=r*p)
    (hdegree : freeDegree q=freeDegree r) : freeLeadingWord q=freeLeadingWord r := by
  apply commuting_words_eq_of_length_eq (shortlexWordList (freeLeadingWord p))
    (shortlexWordList (freeLeadingWord q)) (shortlexWordList (freeLeadingWord r))
  · intro he
    have hd := freeLeadingWord_length p
    rw [he,List.length_nil] at hd
    exact ((nonconstant_iff_freeDegree_pos p).mp hp).ne' hd.symm
  · exact (freeLeadingWord_commute p q hp.ne_zero hq hpq).symm
  · exact (freeLeadingWord_commute p r hp.ne_zero hr hpr).symm
  · simpa only [freeLeadingWord_length] using hdegree

lemma freeCoefficients_sub_smul (q r : NCPolynomial k) (z : ℂ) (w : List (Fin k)) :
    freeCoefficients (q-z•r) w=freeCoefficients q w-z*freeCoefficients r w := by
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid (_-_)) w=_
  simp only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  rfl

lemma freeDegree_sub_smul_le (q r : NCPolynomial k) (z : ℂ) :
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

/-- Each degree of the centralizer has at most one new scalar direction:
subtracting a suitable nonzero multiple cancels the entire top-degree layer.
This is the elementary graded-piece input to Bergman's theorem, not the
unproved assertion that the whole centralizer has a polynomial generator. -/
theorem centralizer_cancel_top_degree (p q r : NCPolynomial k) (hp : Nonconstant p)
    (hq : q≠0) (hr : r≠0) (hpq : p*q=q*p) (hpr : p*r=r*p)
    (hdegree : freeDegree q=freeDegree r) :
    ∃z : ℂ,z≠0 ∧ p*(q-z•r)=(q-z•r)*p ∧
      (q-z•r=0 ∨ freeDegree (q-z•r)<freeDegree q) := by
  let z : ℂ := freeLeadingCoeff q/freeLeadingCoeff r
  have hcq := (freeLeadingCoeff_ne_zero q).mpr hq
  have hcr := (freeLeadingCoeff_ne_zero r).mpr hr
  have hword := centralizer_freeLeadingWord_eq p q r hp hq hr hpq hpr hdegree
  have hcomm : p*(q-z•r)=(q-z•r)*p := by
    simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hpq,hpr]
  refine ⟨z,div_ne_zero hcq hcr,hcomm,?_⟩
  by_cases he : q-z•r=0
  · exact Or.inl he
  right
  have hbound : freeDegree (q-z•r)≤freeDegree q := by
    simpa only [←hdegree,max_self] using freeDegree_sub_smul_le q r z
  apply lt_of_le_of_ne hbound
  intro hsame
  have hw' := centralizer_freeLeadingWord_eq p (q-z•r) q hp he hq hcomm hpq hsame
  have hnonzero := (freeLeadingCoeff_ne_zero (q-z•r)).mpr he
  apply hnonzero
  rw [freeLeadingCoeff_eq_coefficient,hw',freeCoefficients_sub_smul,
    ←freeLeadingCoeff_eq_coefficient]
  rw [hword,←freeLeadingCoeff_eq_coefficient]
  dsimp [z]
  field_simp

end PolynomialWigner
