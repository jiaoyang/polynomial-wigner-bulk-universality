import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integral closedness is preserved by a ring equivalence. The target's
actual fraction ring is transported along the coefficient equivalence. -/
noncomputable section
namespace PolynomialWigner

theorem isIntegrallyClosed_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsIntegrallyClosed A] (e : A ≃+* B) : IsIntegrallyClosed B := by
  letI : Algebra A (FractionRing B) :=
    ((algebraMap B (FractionRing B)).comp e.toRingHom).toAlgebra
  letI : IsFractionRing A (FractionRing B) :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := FractionRing B) e.symm).mp inferInstance
  apply (isIntegrallyClosed_iff (FractionRing B)).mpr
  intro x hx
  have hxA : IsIntegral A x := (e.isIntegral_iff rfl x).mpr hx
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hxA
  exact ⟨e a,ha⟩

end PolynomialWigner
