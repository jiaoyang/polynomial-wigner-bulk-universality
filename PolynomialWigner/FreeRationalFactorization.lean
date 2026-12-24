import PolynomialWigner.FreePolynomialCoefficientSwap

/-! One-inertia of the complex free algebra under rational-function coefficient
extension. Polynomial denominators are cleared explicitly and the scalar-root
factorization theorem is then applied in the outer parameter ring. -/
noncomputable section
namespace PolynomialWigner.FreeField
open Polynomial
variable {k : ℕ}

theorem freeCoefficientExtension_comp
    {F E G : Type*} [CommSemiring F] [CommSemiring E] [CommSemiring G]
    [Algebra F E] [Algebra E G] [Algebra F G] [IsScalarTower F E G]
    (p : FreeAlgebra F (Fin k)) :
    freeCoefficientExtension (E:=G) (freeCoefficientExtension (E:=E) p)=
      freeCoefficientExtension (E:=G) p := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  simp only [freeCoefficientExtension_coeff]
  exact (IsScalarTower.algebraMap_apply F E G _).symm

def freeParameterExtension :
    Polynomial (NCPolynomial k) →+* FreeAlgebra (RatFunc ℂ) (Fin k) :=
  freeCoefficientExtension.comp freePolynomialUnflatten

@[simp] theorem freeParameterExtension_C (a : NCPolynomial k) :
    freeParameterExtension (C a)=freeCoefficientExtension (E:=RatFunc ℂ) a := by
  simp [freeParameterExtension,freeCoefficientExtension_comp]

@[simp] theorem freeParameterExtension_map (f : Polynomial ℂ) :
    freeParameterExtension (k:=k) (f.map (algebraMap ℂ _))=
      algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) f) := by
  simp [freeParameterExtension]

theorem freeParameterExtension_injective :
    Function.Injective (freeParameterExtension (k:=k)) := by
  apply (freeCoefficientExtension_injective
    (RatFunc.algebraMap_injective ℂ)).comp
  exact Function.LeftInverse.injective freePolynomialFlatten_unflatten

theorem freeParameterExtension_clear_denominator
    (a : FreeAlgebra (RatFunc ℂ) (Fin k)) :
    ∃f : Polynomial ℂ, f≠0 ∧ ∃A : Polynomial (NCPolynomial k),
      freeParameterExtension A=
        algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) f)*a := by
  obtain ⟨f,hf,q,hq⟩ := freePolynomial_clear_denominator a
  exact ⟨f,hf,freePolynomialFlatten q,by simpa [freeParameterExtension] using hq⟩

private theorem factor_of_cleared_denominator
    (a : FreeAlgebra (RatFunc ℂ) (Fin k)) (f g : Polynomial ℂ) (hf : f≠0)
    (a₀ : NCPolynomial k)
    (h : algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) f)*a=
      algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) g)*freeCoefficientExtension a₀) :
    a=algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) g/
        algebraMap (Polynomial ℂ) (RatFunc ℂ) f)*freeCoefficientExtension a₀ := by
  have hf' : algebraMap (Polynomial ℂ) (RatFunc ℂ) f≠0 := RatFunc.algebraMap_ne_zero hf
  have hf'' : algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) f)≠0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hf'
  apply mul_left_cancel₀ hf''
  rw [h,←mul_assoc,←map_mul]
  congr 2
  field_simp

/-- Any factor of a nonzero constant free polynomial over `ℂ(t)` is a
nonzero rational scalar times a free polynomial over `ℂ`. Both factors are
produced simultaneously. -/
theorem freeRational_constant_factorization (c : NCPolynomial k) (hc : c≠0)
    (a b : FreeAlgebra (RatFunc ℂ) (Fin k))
    (hrel : a*b=freeCoefficientExtension (E:=RatFunc ℂ) c) :
    ∃r s : RatFunc ℂ, ∃a₀ b₀ : NCPolynomial k,
      r≠0 ∧ s≠0 ∧ a₀≠0 ∧ b₀≠0 ∧
      a=algebraMap (RatFunc ℂ) _ r*freeCoefficientExtension a₀ ∧
      b=algebraMap (RatFunc ℂ) _ s*freeCoefficientExtension b₀ := by
  have hc' : freeCoefficientExtension (E:=RatFunc ℂ) c≠0 :=
    (map_ne_zero_iff _ (freeCoefficientExtension_injective (algebraMap ℂ (RatFunc ℂ)).injective)).mpr hc
  have ha : a≠0 := by intro hz; simp [hz] at hrel; exact hc' hrel.symm
  have hb : b≠0 := by intro hz; simp [hz] at hrel; exact hc' hrel.symm
  obtain ⟨f,hf,A,hA⟩ := freeParameterExtension_clear_denominator a
  obtain ⟨g,hg,B,hB⟩ := freeParameterExtension_clear_denominator b
  have hAB : A*B=(f*g).map (algebraMap ℂ _)*C c := by
    apply freeParameterExtension_injective
    rw [map_mul,hA,hB,map_mul,freeParameterExtension_map,freeParameterExtension_C,
      map_mul,map_mul]
    have hs := Algebra.commutes
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) a
    calc
      _ = (algebraMap (RatFunc ℂ) _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) f)*
        algebraMap (RatFunc ℂ) _ (algebraMap (Polynomial ℂ) (RatFunc ℂ) g))*(a*b) := by
          rw [mul_assoc,←mul_assoc a,←hs]
          simp only [mul_assoc]
      _ = _ := by rw [hrel]
  obtain ⟨u,v,a₀,b₀,hu,hv⟩ := freeScalarPolynomial_factorization (f*g) (mul_ne_zero hf hg) c hc A B hAB
  have ha' := factor_of_cleared_denominator a f u hf a₀ (by
    rw [←hA,hu,map_mul,freeParameterExtension_map,freeParameterExtension_C])
  have hb' := factor_of_cleared_denominator b g v hg b₀ (by
    rw [←hB,hv,map_mul,freeParameterExtension_map,freeParameterExtension_C])
  refine ⟨_,_,a₀,b₀,?_,?_,?_,?_,ha',hb'⟩
  · intro hz
    exact ha (by simpa [hz] using ha')
  · intro hz
    exact hb (by simpa [hz] using hb')
  · intro hz
    exact ha (by simpa [hz] using ha')
  · intro hz
    exact hb (by simpa [hz] using hb')

end PolynomialWigner.FreeField
