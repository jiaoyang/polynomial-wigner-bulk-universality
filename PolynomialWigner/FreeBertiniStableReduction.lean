import PolynomialWigner.FreeFactorIntertwiners

/-! Canonical scalar normalization and the actual infinite-family reduction
for free Bertini. A finite stable-association class is the sole remaining
factorization-theoretic input after polynomial centralizer generation. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Normalize the actual shortlex leading coefficient. -/
def freeScalarNormalize (p : NCPolynomial k) : NCPolynomial k :=
  (freeLeadingCoeff p)⁻¹ • p

@[simp] theorem freeLeadingCoeff_scalarNormalize (p : NCPolynomial k) (hp : p≠0) :
    freeLeadingCoeff (freeScalarNormalize p)=1 := by
  rw [freeScalarNormalize,freeLeadingCoeff_smul,
    inv_mul_cancel₀ ((freeLeadingCoeff_ne_zero p).mpr hp)]

theorem freeScalarNormalize_recover (p : NCPolynomial k) (hp : p≠0) :
    freeLeadingCoeff p • freeScalarNormalize p=p := by
  rw [freeScalarNormalize,smul_smul,mul_inv_cancel₀ ((freeLeadingCoeff_ne_zero p).mpr hp),one_smul]

theorem smul_eq_of_freeScalarNormalize_eq (p q : NCPolynomial k) (hp : p≠0) (hq : q≠0)
    (he : freeScalarNormalize p=freeScalarNormalize q) :
    q=(freeLeadingCoeff q/freeLeadingCoeff p) • p := by
  calc
    q=freeLeadingCoeff q • freeScalarNormalize q := (freeScalarNormalize_recover q hq).symm
    _=freeLeadingCoeff q • freeScalarNormalize p := by rw [he]
    _=_ := by rw [freeScalarNormalize,smul_smul,div_eq_mul_inv]

theorem freeStableAssociated_scalarNormalize (p : NCPolynomial k) (hp : p≠0) :
    FreeStableAssociated p (freeScalarNormalize p) := by
  let u : (NCPolynomial k)ˣ := Units.map (algebraMap ℂ (NCPolynomial k))
    (Units.mk0 (freeLeadingCoeff p)⁻¹ (inv_ne_zero ((freeLeadingCoeff_ne_zero p).mpr hp)))
  exact freeStableAssociated_unit_mul p u

/-- The concrete stable-association class modulo nonzero scalar multiples. -/
def freeMonicStableClass (p : NCPolynomial k) : Set (NCPolynomial k) :=
  {q | FreeStableAssociated p q ∧ freeLeadingCoeff q=1}

/-- Infinitely many reducible levels force infinitely many genuinely distinct
normalized stable associates. All factors, intertwiners, scalar normalization,
and injectivity are derived from the original free polynomial. -/
theorem infinite_monic_stable_class_of_infinite_reducible_levels
    (p : NCPolynomial k) (hp : Nonconstant p)
    (hcentral : ∀r : NCPolynomial k,p*r=r*p →
      ∃f : Polynomial ℂ,r=Polynomial.aeval p f)
    (hbad : {z : ℂ | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Infinite) :
    (freeMonicStableClass p).Infinite := by
  classical
  obtain ⟨n,hn,S,hS,hfactors⟩ := infinite_reducible_levels_fixed_degree p hp hbad
  letI : Infinite S := Set.infinite_coe_iff.mpr hS
  have hex (z : S) : ∃a b : NCPolynomial k,
      p-algebraMap ℂ (NCPolynomial k) (z:ℂ)=a*b ∧ Nonconstant a ∧ Nonconstant b ∧
        freeDegree a=n ∧ FreeStableAssociated p (b*a+algebraMap ℂ (NCPolynomial k) (z:ℂ)) :=
    (hfactors z z.property).2
  choose a b hab ha hb hdeg hstable using hex
  let q : S → NCPolynomial k := fun z=>b z*a z+algebraMap ℂ (NCPolynomial k) (z:ℂ)
  have hq (z : S) : q z≠0 := by
    have hinter := scalar_level_factor_intertwine p (a z) (b z) z (hab z)
    change p*a z=a z*q z at hinter
    intro hz
    rw [hz,mul_zero] at hinter
    exact (mul_ne_zero hp.ne_zero (ha z).ne_zero) hinter
  let f : S → NCPolynomial k := fun z=>freeScalarNormalize (q z)
  have hinj : Function.Injective f := by
    intro z w he
    have hs := smul_eq_of_freeScalarNormalize_eq (q z) (q w) (hq z) (hq w) he
    apply Subtype.ext
    exact scalar_levels_eq_of_smul_swapped_factor p (a z) (b z) (a w) (b w) z w
      (freeLeadingCoeff (q w)/freeLeadingCoeff (q z)) hp (ha z) (hb z) (ha w) (hb w)
      (hab z) (hab w) hs hcentral
  apply (Set.infinite_range_of_injective hinj).mono
  rintro r ⟨z,rfl⟩
  exact ⟨(hstable z).trans (freeStableAssociated_scalarNormalize (q z) (hq z)),
    freeLeadingCoeff_scalarNormalize (q z) (hq z)⟩

/-- The complete finite-family step of free Bertini. The separate stable-class
finiteness theorem can be inserted directly into this concrete implication. -/
theorem finite_reducible_levels_of_finite_monic_stable_class
    (p : NCPolynomial k) (hp : Nonconstant p)
    (hcentral : ∀r : NCPolynomial k,p*r=r*p →
      ∃f : Polynomial ℂ,r=Polynomial.aeval p f)
    (hfinite : (freeMonicStableClass p).Finite) :
    {z : ℂ | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Finite := by
  by_contra hbad
  exact (infinite_monic_stable_class_of_infinite_reducible_levels p hp hcentral hbad) hfinite

end PolynomialWigner
