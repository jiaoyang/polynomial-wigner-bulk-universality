import PolynomialWigner.FreeFactorIntertwiners
import PolynomialWigner.FreeCentralizerTheorem
import PolynomialWigner.FiniteFreeIntertwiners

/-! Free Bertini in every degree for the literal complex free polynomial
algebra. Bounded factor intertwiners have finitely many targets by the proved
Gauss-valuation/ultraproduct argument. The actual polynomial centralizer
makes each such target occur at only one scalar level. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Free Bertini: a noncomposite nonconstant free polynomial has only finitely
many reducible complex scalar levels, with no degree restriction. -/
theorem noncomposite_reducible_levels_finite (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) :
    {z : ℂ | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}.Finite := by
  classical
  let Bad : Set ℂ := {z | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) z)}
  change Bad.Finite
  by_contra hbad
  letI : Infinite Bad := Set.infinite_coe_iff.mpr hbad
  have hex (z : Bad) : ∃a b : NCPolynomial k,
      p-algebraMap ℂ (NCPolynomial k) (z:ℂ)=a*b ∧ Nonconstant a ∧ Nonconstant b ∧
        freeDegree a<freeDegree p ∧ freeDegree b<freeDegree p := by
    simpa only [freeDegree_sub_scalar] using exists_nonconstant_factors_of_not_irreducible
      (p-algebraMap ℂ (NCPolynomial k) (z:ℂ)) ((nonconstant_sub_scalar_iff p z).mpr hp) z.property
  choose a b hab ha hb hda hdb using hex
  let q : Bad → NCPolynomial k := fun z=>b z*a z+algebraMap ℂ (NCPolynomial k) (z:ℂ)
  have hinter (z : Bad) : p*a z=a z*q z :=
    scalar_level_factor_intertwine p (a z) (b z) z (hab z)
  have hq0 (z : Bad) : q z≠0 := by
    intro hz
    have hh := hinter z
    rw [hz,mul_zero] at hh
    exact (mul_ne_zero hp.ne_zero (ha z).ne_zero) hh
  have hqdeg (z : Bad) : freeDegree (q z)=freeDegree p := by
    have hh := congrArg freeDegree (hinter z)
    rw [freeDegree_mul p (a z) hp.ne_zero (ha z).ne_zero,
      freeDegree_mul (a z) (q z) (ha z).ne_zero (hq0 z)] at hh
    omega
  have hinj : Function.Injective q := by
    intro z w hzw
    apply Subtype.ext
    exact scalar_levels_eq_of_same_swapped_factor p (a z) (b z) (a w) (b w) z w hp
      (ha z) (hb z) (ha w) (hb w) (hab z) (hab w) hzw (noncomposite_centralizer p hp hncmp)
  have hfinite := FreeField.finite_bounded_intertwiner_targets p (freeDegree p) (freeDegree p)
  apply (Set.infinite_range_of_injective hinj)
  apply hfinite.subset
  rintro r ⟨z,rfl⟩
  exact ⟨(hqdeg z).le,a z,(ha z).ne_zero,(hda z).le,hinter z⟩

/-- The exceptional set and actual irreducibility statement over ℂ. -/
theorem noncomposite_irreducible_complex_levels (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) :
    ∃T : Set ℂ,T.Finite ∧ ∀z∉T,Irreducible (p-algebraMap ℂ (NCPolynomial k) z) := by
  refine ⟨{z | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) z)},
    noncomposite_reducible_levels_finite p hp hncmp,?_⟩
  intro z hz
  exact not_not.mp hz

/-- Real energy levels inherit the unconditional finite exceptional set,
matching the same-pencil deterministic assembly interface. -/
theorem noncomposite_irreducible_real_levels (p : NCPolynomial k)
    (hp : Nonconstant p) (hncmp : Noncomposite p) :
    ∃T : Set ℝ,T.Finite ∧ ∀E∉T,Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ)) := by
  refine ⟨{E | ¬Irreducible (p-algebraMap ℂ (NCPolynomial k) (E:ℂ))},?_,?_⟩
  · exact (noncomposite_reducible_levels_finite p hp hncmp).preimage Complex.ofReal_injective.injOn
  · intro E hE
    exact not_not.mp hE

end PolynomialWigner
