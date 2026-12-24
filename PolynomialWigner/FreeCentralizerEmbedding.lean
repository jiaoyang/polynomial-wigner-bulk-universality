import PolynomialWigner.FreeCentralizerElimination

/-! Injectivity of the constructed periodic projection on a centralizer.
This establishes both polynomial-ring embeddability and commutativity of the
actual centralizer without assuming either conclusion. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000

lemma polynomial_aeval_ne_zero_of_nonconstant (f : Polynomial ℂ)
    (hf : ∀z : ℂ,f≠Polynomial.C z) (a : Polynomial ℂ) (ha : a≠0) :
    Polynomial.aeval f a≠0 := by
  rw [←Polynomial.comp_eq_aeval]
  intro hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with h|⟨_,h⟩
  · exact ha h
  · exact hf _ h

lemma centralizer_coe_aeval (p : NCPolynomial k) (q : freeCentralizer p) (a : Polynomial ℂ) :
    ((Polynomial.aeval q a : freeCentralizer p):NCPolynomial k)=Polynomial.aeval (q:NCPolynomial k) a :=
  (Polynomial.aeval_algHom_apply (freeCentralizer p).val q a).symm

lemma commute_of_nonzero_left_factor (p a b : NCPolynomial k) (ha : a≠0)
    (hpa : p*a=a*p) (hpab : p*(a*b)=(a*b)*p) : p*b=b*p := by
  apply mul_left_cancel₀ ha
  calc
    a*(p*b)=(p*a)*b := by rw [hpa,mul_assoc]
    _ = p*(a*b) := mul_assoc _ _ _
    _ = (a*b)*p := hpab
    _ = a*(b*p) := mul_assoc _ _ _

/-- Any polynomial-valued homomorphism on this centralizer with nonconstant
image is injective. Elimination first forces the defining polynomial to have
nonconstant image, then excludes every nonzero kernel element. -/
theorem centralizer_polynomial_hom_injective (p : NCPolynomial k) (hp : Nonconstant p)
    (F : freeCentralizer p →ₐ[ℂ] Polynomial ℂ)
    (hF : ∃q : freeCentralizer p,∀z : ℂ,F q≠Polynomial.C z) : Function.Injective F := by
  let P : freeCentralizer p := ⟨p,(mem_freeCentralizer p p).mpr rfl⟩
  obtain ⟨q,hq⟩ := hF
  have hqnc : Nonconstant (q:NCPolynomial k) := by
    intro z hz
    apply hq z
    have hqz : q=algebraMap ℂ (freeCentralizer p) z := Subtype.ext hz
    rw [hqz,AlgHom.commutes]
    rfl
  have hP : ∀z : ℂ,F P≠Polynomial.C z := by
    intro z hz
    let a : NCPolynomial k := p-algebraMap ℂ (NCPolynomial k) z
    have ha : a≠0 := sub_ne_zero.mpr (hp z)
    have hqa : (q:NCPolynomial k)*a=a*(q:NCPolynomial k) :=
      (show Commute (q:NCPolynomial k) p from ((mem_freeCentralizer p q).mp q.property).symm).sub_right
        (Algebra.commute_algebraMap_right z (q:NCPolynomial k)) |>.eq
    obtain ⟨A,hA,r,hrq,hAr⟩ := commuting_divides_univariate (q:NCPolynomial k) a hqnc ha hqa
    have hpa : p*a=a*p :=
      (Commute.refl p).sub_right (Algebra.commute_algebraMap_right z p) |>.eq
    have hpAr : p*(a*r)=(a*r)*p := by
      rw [←hAr]
      exact (mem_freeCentralizer p _).mp
        (aeval_mem_subalgebra (freeCentralizer p) (q:NCPolynomial k) q.property A)
    have hpr := commute_of_nonzero_left_factor p a r ha hpa hpAr
    let R : freeCentralizer p := ⟨r,(mem_freeCentralizer p r).mpr hpr⟩
    have he : Polynomial.aeval q A=(P-algebraMap ℂ (freeCentralizer p) z)*R := by
      apply Subtype.ext
      change ((Polynomial.aeval q A:freeCentralizer p):NCPolynomial k)=a*r
      rw [centralizer_coe_aeval]
      exact hAr
    have heF := congrArg F he
    rw [←Polynomial.aeval_algHom_apply] at heF
    simp only [map_mul,map_sub,AlgHom.commutes,hz] at heF
    have hzero : Polynomial.aeval (F q) A=0 := by simpa using heF
    exact polynomial_aeval_ne_zero_of_nonconstant (F q) hq A hA hzero
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  by_contra hx0
  have hxv : (x:NCPolynomial k)≠0 := by
    intro h
    exact hx0 (Subtype.ext h)
  obtain ⟨A,hA,r,hr,hAr⟩ := commuting_divides_univariate p (x:NCPolynomial k) hp hxv
    ((mem_freeCentralizer p x).mp x.property)
  let R : freeCentralizer p := ⟨r,(mem_freeCentralizer p r).mpr hr⟩
  have he : Polynomial.aeval P A=x*R := by
    apply Subtype.ext
    change ((Polynomial.aeval P A:freeCentralizer p):NCPolynomial k)=(x:NCPolynomial k)*r
    rw [centralizer_coe_aeval]
    exact hAr
  have heF := congrArg F he
  rw [←Polynomial.aeval_algHom_apply] at heF
  rw [map_mul,hx,zero_mul] at heF
  exact polynomial_aeval_ne_zero_of_nonconstant (F P) hP A hA heF

/-- Every actual nonconstant free-polynomial centralizer embeds as a
subalgebra of the ordinary polynomial ring. The homomorphism is constructed,
not supplied as a hypothesis. -/
theorem centralizer_embeds_polynomial (p : NCPolynomial k) (hp : Nonconstant p) :
    ∃F : freeCentralizer p →ₐ[ℂ] Polynomial ℂ,Function.Injective F := by
  obtain ⟨F,hF⟩ := centralizer_exists_polynomial_hom p hp
  exact ⟨F,centralizer_polynomial_hom_injective p hp F hF⟩

/-- The centralizer of a nonconstant literal free polynomial is commutative. -/
theorem freeCentralizer_commutative (p q r : NCPolynomial k) (hp : Nonconstant p)
    (hq : p*q=q*p) (hr : p*r=r*p) : q*r=r*q := by
  obtain ⟨F,hF⟩ := centralizer_embeds_polynomial p hp
  let Q : freeCentralizer p := ⟨q,(mem_freeCentralizer p q).mpr hq⟩
  let R : freeCentralizer p := ⟨r,(mem_freeCentralizer p r).mpr hr⟩
  have he : Q*R=R*Q := hF (by rw [map_mul,map_mul,mul_comm])
  exact congrArg Subtype.val he

end PolynomialWigner
