import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-! Detecting transcendental elements by actual valuation subrings. Localize
the polynomial ring in the inverse element at its zero prime, then dominate
that local ring by a valuation ring. This supplies the valuative step in the
finite-intertwiner argument without any algebraic-curve hypothesis. -/
noncomputable section
namespace PolynomialWigner
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem transcendental_exists_excluding_valuationSubring (x : K)
    (hx : Transcendental F x) :
    ∃V : ValuationSubring K,(∀c:F,algebraMap F K c∈V) ∧ x∉V := by
  have hx0 : x≠0 := by intro h; subst x; exact hx isAlgebraic_zero
  have hxi : Transcendental F x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  have hinj := transcendental_iff_injective.mp hxi
  let P : Ideal (Polynomial F) := Ideal.span {Polynomial.X}
  letI : P.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let R := Localization.AtPrime P
  let ev : Polynomial F →+* K := (Polynomial.aeval x⁻¹).toRingHom
  have hunits : ∀y:P.primeCompl,IsUnit (ev y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hy : (y:Polynomial F)=0 := hinj (by simpa using h)
    exact y.property (hy ▸ Ideal.zero_mem P)
  let f : R →+* K := IsLocalization.lift (S:=R) hunits
  have hf (q : Polynomial F) : f (algebraMap (Polynomial F) R q)=Polynomial.aeval x⁻¹ q :=
    IsLocalization.lift_eq hunits q
  obtain ⟨V,hV,hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  letI : IsLocalHom (f.codRestrict V.toSubring hV) := hlocal
  refine ⟨V,?_,?_⟩
  · intro c
    have hc := hV (algebraMap (Polynomial F) R (Polynomial.C c))
    simpa only [hf,Polynomial.aeval_C] using hc
  · intro hxV
    have hxinvV : x⁻¹∈V := by
      have h := hV (algebraMap (Polynomial F) R Polynomial.X)
      simpa only [hf,Polynomial.aeval_X] using h
    have hunit : IsUnit ((f.codRestrict V.toSubring hV)
        (algebraMap (Polynomial F) R Polynomial.X)) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨⟨x,hxV⟩,Subtype.ext ?_⟩
      change f (algebraMap (Polynomial F) R Polynomial.X)*x=1
      rw [hf,Polynomial.aeval_X,inv_mul_cancel₀ hx0]
    have hunitR : IsUnit (algebraMap (Polynomial F) R Polynomial.X) :=
      IsUnit.of_map (f.codRestrict V.toSubring hV) _ hunit
    have hnot := (IsLocalization.AtPrime.isUnit_to_map_iff R P Polynomial.X).mp hunitR
    exact hnot (Ideal.subset_span (Set.mem_singleton _))

/-- Membership in every valuation subring containing the base field forces
algebraicity over that field. -/
theorem isAlgebraic_of_mem_all_valuationSubrings (x : K)
    (hx : ∀V : ValuationSubring K,(∀c:F,algebraMap F K c∈V) → x∈V) :
    IsAlgebraic F x := by
  by_contra h
  obtain ⟨V,hV,hxV⟩ := transcendental_exists_excluding_valuationSubring x h
  exact hxV (hx V hV)

/-- Over an algebraically closed base, the valuative criterion gives an
actual scalar in the base field. -/
theorem exists_scalar_of_mem_all_valuationSubrings [IsAlgClosed F] (x : K)
    (hx : ∀V : ValuationSubring K,(∀c:F,algebraMap F K c∈V) → x∈V) :
    ∃c:F,algebraMap F K c=x := by
  have hxi := (isAlgebraic_iff_isIntegral).mp (isAlgebraic_of_mem_all_valuationSubrings x hx)
  let A := Algebra.adjoin F {x}
  letI : Algebra.IsIntegral F A := Algebra.IsIntegral.adjoin (by simpa using hxi)
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=F) (K:=A)).2
    ⟨x,Algebra.self_mem_adjoin_singleton F x⟩
  exact ⟨c,congrArg Subtype.val hc⟩

end PolynomialWigner
