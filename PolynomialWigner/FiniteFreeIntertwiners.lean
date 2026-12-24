import PolynomialWigner.FreePolynomialGerms
import PolynomialWigner.FreeIntertwinerScalarRigidity

/-! Finiteness of bounded-degree targets of actual polynomial intertwiners.
An infinite sequence lifts, with explicitly bounded word support, to the
ultraproduct field. Valuative scalar rigidity makes its finitely many target
coefficients constant, contradicting pairwise distinctness. -/
noncomputable section
open Filter
namespace PolynomialWigner.FreeField
variable {F : Type*} [Field F] [IsAlgClosed F] {k : ℕ}

theorem finite_bounded_intertwiner_targets (p : FreeAlgebra F (Fin k)) (n m : ℕ) :
    {q : FreeAlgebra F (Fin k) | freeDegree q≤m ∧
      ∃a : FreeAlgebra F (Fin k),a≠0 ∧ freeDegree a≤n ∧ p*a=a*q}.Finite := by
  classical
  let T : Set (FreeAlgebra F (Fin k)) := {q | freeDegree q≤m ∧
      ∃a : FreeAlgebra F (Fin k),a≠0 ∧ freeDegree a≤n ∧ p*a=a*q}
  change T.Finite
  by_contra hT
  let e : ℕ ↪ T := Set.Infinite.natEmbedding T hT
  let q : ℕ→FreeAlgebra F (Fin k) := fun j=>(e j).val
  have hqinj : Function.Injective q := fun i j h=>e.injective (Subtype.ext h)
  have hqdeg (j : ℕ) : freeDegree (q j)≤m := (e j).property.1
  have hex (j : ℕ) : ∃a : FreeAlgebra F (Fin k),a≠0 ∧ freeDegree a≤n ∧ p*a=a*q j :=
    (e j).property.2
  choose a ha hdeg hrel using hex
  let U := hyperfilter ℕ
  let K := Germ (U:Filter ℕ) F
  let C : F →+* K := (Germ.coeRingHom (U:Filter ℕ)).comp (Pi.constRingHom ℕ F)
  letI : Algebra F K := C.toAlgebra
  let S := boundedFreeWords k n
  let V := boundedFreeWords k m
  have has (j : ℕ) (w : List (Fin k)) (hw : w∉S) :
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (a j)) w=0 :=
    coefficients_support_boundedFreeWords (a j) n (hdeg j) w hw
  have hqs (j : ℕ) (w : List (Fin k)) (hw : w∉V) :
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (q j)) w=0 :=
    coefficients_support_boundedFreeWords (q j) m (hqdeg j) w hw
  let P := freeCoefficientMap C p
  let A := freeGermPolynomial (U:Filter ℕ) S a has
  let Q := freeGermPolynomial (U:Filter ℕ) V q hqs
  have hA : A≠0 := freeGermPolynomial_ne_zero _ S a has ha
  have hPA : P*A=A*Q := freeGermPolynomial_intertwines _ p S V a q has hqs hrel
  have hP (w : List (Fin k)) : ∃c:F,algebraMap F K c=freeCoefficients P w := by
    refine ⟨freeCoefficients p w,?_⟩
    exact (freeCoefficientMap_coeff C p w).symm
  have hQ (w : List (Fin k)) : ∃c:F,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid Q) w=Germ.const c := by
    obtain ⟨c,hc⟩ := intertwiner_coefficients_scalar P Q A hA hPA hP w
    exact ⟨c,hc.symm⟩
  obtain ⟨q₀,hq₀⟩ := freeGermPolynomial_eventually_constant (U:Filter ℕ) V q hqs hQ
  obtain ⟨j₀,hj₀⟩ := hq₀.exists
  have hevent : ∀ᶠj in (U:Filter ℕ),j=j₀ :=
    hq₀.mono (fun j hj=>hqinj (hj.trans hj₀.symm))
  exact (Set.finite_singleton j₀).nmem_hyperfilter hevent

end PolynomialWigner.FreeField
