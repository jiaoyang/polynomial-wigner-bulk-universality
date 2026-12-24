import PolynomialWigner.FreeCentralizerCommRing
import PolynomialWigner.PolynomialLuroth
import PolynomialWigner.IntegralClosedRingEquiv

/-! Pulling the proved polynomial Lüroth generator back through the actual
free-centralizer embedding. Integral closedness is the explicit remaining
input to this adapter. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

theorem centralizer_polynomial_generator_of_integrallyClosed
    (p : NCPolynomial k) (hp : Nonconstant p)
    (hclosed : @IsIntegrallyClosed (freeCentralizer p) (centralizerCommRing p hp)) :
    ∃ q : NCPolynomial k, Nonconstant q ∧ p*q=q*p ∧
      ∀ r : NCPolynomial k, p*r=r*p → ∃ a : Polynomial ℂ,r=Polynomial.aeval q a := by
  letI := centralizerCommRing p hp
  letI : IsIntegrallyClosed (freeCentralizer p) := hclosed
  obtain ⟨F,hF⟩ := centralizer_embeds_polynomial p hp
  letI : IsIntegrallyClosed F.range :=
    isIntegrallyClosed_of_ringEquiv (AlgEquiv.ofInjective F hF).toRingEquiv
  let P : freeCentralizer p := ⟨p,(mem_freeCentralizer p p).mpr rfl⟩
  have hnc (z : ℂ) : F P ≠ Polynomial.C z := by
    intro hz
    have he : P=algebraMap ℂ (freeCentralizer p) z := hF (hz.trans (F.commutes z).symm)
    exact hp z (congrArg Subtype.val he)
  have hd : 0 < (F P).natDegree := by
    by_contra hn
    exact hnc _ (Polynomial.eq_C_of_natDegree_eq_zero (by omega))
  obtain ⟨h,hh,hhdeg,hgen⟩ := polynomial_subalgebra_composition_generator F.range
    ⟨F P,⟨P,rfl⟩,hd⟩
  obtain ⟨Q,hQ⟩ := hh
  change F Q=h at hQ
  have hQnc : Nonconstant (Q:NCPolynomial k) := by
    intro z hz
    have he : Q=algebraMap ℂ (freeCentralizer p) z := Subtype.ext hz
    have hf : h=Polynomial.C z := by rw [←hQ,he,F.commutes]; rfl
    rw [hf,Polynomial.natDegree_C] at hhdeg
    omega
  refine ⟨Q,hQnc,(mem_freeCentralizer p Q).mp Q.property,?_⟩
  intro r hr
  let R : freeCentralizer p := ⟨r,(mem_freeCentralizer p r).mpr hr⟩
  obtain ⟨a,ha⟩ := hgen (F R) ⟨R,rfl⟩
  have he : R=Polynomial.aeval Q a := by
    apply hF
    rw [←Polynomial.aeval_algHom_apply,←Polynomial.comp_eq_aeval,hQ]
    exact ha
  refine ⟨a,?_⟩
  simpa only [centralizer_coe_aeval] using congrArg Subtype.val he

end PolynomialWigner
