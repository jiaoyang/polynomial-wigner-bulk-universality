import PolynomialWigner.FreeScalarFactorization
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integer

/-! Coefficient scalar extension of the literal free algebra and finite
denominator clearing. These constructions connect the proved field-uniform
two-generator algorithm to the polynomial specialization argument. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner.FreeField
section Extension
variable {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {k : ℕ}

def freeCoefficientExtension : FreeAlgebra F (Fin k) →+* FreeAlgebra E (Fin k) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toRingHom.comp
    (((MonoidAlgebra.lift F (FreeMonoid (Fin k)) (MonoidAlgebra E (FreeMonoid (Fin k))))
      (MonoidAlgebra.of E (FreeMonoid (Fin k)))).toRingHom.comp
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingHom)

theorem freeCoefficientExtension_coeff (p : FreeAlgebra F (Fin k)) (w : List (Fin k)) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeCoefficientExtension (E:=E) p)) w=
      algebraMap F E ((FreeAlgebra.equivMonoidAlgebraFreeMonoid p) w) := by
  classical
  change (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm _)) w=_
  rw [AlgEquiv.apply_symm_apply]
  change (((MonoidAlgebra.lift F (FreeMonoid (Fin k)) (MonoidAlgebra E (FreeMonoid (Fin k))))
    (MonoidAlgebra.of E (FreeMonoid (Fin k)))) (FreeAlgebra.equivMonoidAlgebraFreeMonoid p)) w=_
  rw [MonoidAlgebra.lift_apply]
  change (∑ v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).support,
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid p) v •
      (Finsupp.single v (1:E))) w=_
  simp only [Finsupp.finset_sum_apply,Finsupp.smul_apply]
  change (∑ v ∈ (show List (Fin k) →₀ F from FreeAlgebra.equivMonoidAlgebraFreeMonoid p).support,
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid p) v • (Finsupp.single v (1:E)) w)=_
  rw [Finset.sum_eq_single w]
  · simp [MonoidAlgebra.of_apply,Finsupp.smul_apply,Algebra.smul_def]
  · intro v hv hne
    simp [MonoidAlgebra.of_apply,Finsupp.smul_apply,Finsupp.single_apply,hne]
  · intro hw
    have hz : (FreeAlgebra.equivMonoidAlgebraFreeMonoid p) w=0 := Finsupp.not_mem_support_iff.mp hw
    rw [hz,zero_smul]

theorem freeCoefficientExtension_injective
    (h : Function.Injective (algebraMap F E)) :
    Function.Injective (freeCoefficientExtension (F:=F) (E:=E) (k:=k)) := by
  intro p q hpq
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  apply h
  rw [←freeCoefficientExtension_coeff,←freeCoefficientExtension_coeff,hpq]

@[simp] theorem freeCoefficientExtension_scalar (z : F) :
    freeCoefficientExtension (E:=E) (algebraMap F (FreeAlgebra F (Fin k)) z)=
      algebraMap E (FreeAlgebra E (Fin k)) (algebraMap F E z) := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  rw [freeCoefficientExtension_coeff]
  simp only [AlgEquiv.commutes]
  change algebraMap F E (Finsupp.single ([] : List (Fin k)) z w)=
    Finsupp.single [] (algebraMap F E z) w
  by_cases hw : w=[] <;> simp [Finsupp.single_apply,hw]

@[simp] theorem freeCoefficientExtension_generator (i : Fin k) :
    freeCoefficientExtension (E:=E) (FreeAlgebra.ι F i)=FreeAlgebra.ι E i := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  rw [freeCoefficientExtension_coeff]
  simp only [FreeAlgebra.equivMonoidAlgebraFreeMonoid,AlgEquiv.ofAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  change algebraMap F E (Finsupp.single ([i] : List (Fin k)) (1:F) w)=
    Finsupp.single [i] (1:E) w
  by_cases hw : w=[i] <;> simp [Finsupp.single_apply,hw]

end Extension

theorem freePolynomial_clear_denominator {k : ℕ}
    (p : FreeAlgebra (RatFunc ℂ) (Fin k)) :
    ∃f : Polynomial ℂ, f≠0 ∧ ∃q : FreeAlgebra (Polynomial ℂ) (Fin k),
      freeCoefficientExtension q=
        algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k))
          (algebraMap (Polynomial ℂ) (RatFunc ℂ) f)*p := by
  classical
  let h : List (Fin k) →₀ RatFunc ℂ := FreeAlgebra.equivMonoidAlgebraFreeMonoid p
  obtain ⟨f,hf⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial ℂ)) h.support (fun w=>h w)
  let numerator (w : List (Fin k)) : Polynomial ℂ :=
    if hw : w∈h.support then Classical.choose (hf w hw) else 0
  let qcoeff : List (Fin k) →₀ Polynomial ℂ :=
    Finsupp.onFinset h.support numerator (by
      intro w hw
      by_contra hnot
      apply hw
      dsimp only [numerator]
      rw [dif_neg hnot])
  let q : FreeAlgebra (Polynomial ℂ) (Fin k) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm qcoeff
  refine ⟨f,(mem_nonZeroDivisors_iff_ne_zero.mp f.property),q,?_⟩
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  rw [freeCoefficientExtension_coeff,←Algebra.smul_def,map_smul]
  change algebraMap (Polynomial ℂ) (RatFunc ℂ)
    ((FreeAlgebra.equivMonoidAlgebraFreeMonoid q) w)=
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (f:Polynomial ℂ)*h w
  have hq : (FreeAlgebra.equivMonoidAlgebraFreeMonoid q) w=numerator w := by
    simp [q,qcoeff]
  rw [hq]
  by_cases hw : w∈h.support
  · dsimp [numerator]
    rw [dif_pos hw]
    simpa only [Algebra.smul_def] using Classical.choose_spec (hf w hw)
  · dsimp only [numerator]
    rw [dif_neg hw,map_zero]
    exact (mul_eq_zero_of_right _ (Finsupp.not_mem_support_iff.mp hw)).symm

end PolynomialWigner.FreeField
