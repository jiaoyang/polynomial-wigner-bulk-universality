import PolynomialWigner.FreeScalarExtension
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! Finite-support polynomial families over a filter and their coefficient
germs. Every lift is constructed from a fixed finite word set; the eventual
nonvanishing and eventual constancy statements use that support explicitly. -/
noncomputable section
open scoped BigOperators
open Filter
namespace PolynomialWigner.FreeField
variable {F E H : Type*} [CommSemiring F] [CommSemiring E] [CommSemiring H] {k : ℕ}

def freeCoefficientMap (f : F →+* E) : FreeAlgebra F (Fin k) →+* FreeAlgebra E (Fin k) :=
  @freeCoefficientExtension F E _ _ f.toAlgebra k

theorem freeCoefficientMap_coeff (f : F →+* E) (p : FreeAlgebra F (Fin k))
    (w : List (Fin k)) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeCoefficientMap f p)) w=
      f ((FreeAlgebra.equivMonoidAlgebraFreeMonoid p) w) :=
  @freeCoefficientExtension_coeff F E _ _ f.toAlgebra k p w

theorem freeCoefficientMap_comp (f : F →+* E) (g : E →+* H) (p : FreeAlgebra F (Fin k)) :
    freeCoefficientMap g (freeCoefficientMap f p)=freeCoefficientMap (g.comp f) p := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  simp only [freeCoefficientMap_coeff,RingHom.comp_apply]

theorem freeCoefficientMap_id (p : FreeAlgebra F (Fin k)) :
    freeCoefficientMap (RingHom.id F) p=p := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  exact freeCoefficientMap_coeff (RingHom.id F) p w

section Families
variable {ι : Type*}

def freeFamilyPolynomial (S : Finset (List (Fin k)))
    (p : ι → FreeAlgebra F (Fin k))
    (hs : ∀n w,w∉S → (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w=0) :
    FreeAlgebra (ι → F) (Fin k) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
    (Finsupp.onFinset S (fun w n => (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w)
      (by intro w hw; by_contra hn; exact hw (funext (fun n=>hs n w hn))))

theorem freeFamilyPolynomial_coeff (S : Finset (List (Fin k)))
    (p : ι → FreeAlgebra F (Fin k)) (hs) (w : List (Fin k)) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeFamilyPolynomial S p hs)) w=
      fun n => (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w := by
  simp [freeFamilyPolynomial]

theorem freeFamilyPolynomial_eval (S : Finset (List (Fin k)))
    (p : ι → FreeAlgebra F (Fin k)) (hs) (n : ι) :
    freeCoefficientMap (Pi.evalRingHom (fun _ : ι=>F) n) (freeFamilyPolynomial S p hs)=p n := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  rw [freeCoefficientMap_coeff,freeFamilyPolynomial_coeff]
  rfl

theorem freeFamilyPolynomial_ext (p q : FreeAlgebra (ι→F) (Fin k))
    (h : ∀n,freeCoefficientMap (Pi.evalRingHom (fun _ : ι=>F) n) p=
      freeCoefficientMap (Pi.evalRingHom (fun _ : ι=>F) n) q) : p=q := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w n
  have hh := congrArg (fun r:FreeAlgebra F (Fin k)=>(FreeAlgebra.equivMonoidAlgebraFreeMonoid r) w) (h n)
  simpa only [freeCoefficientMap_coeff] using hh

def freeGermPolynomial (l : Filter ι) (S : Finset (List (Fin k)))
    (p : ι → FreeAlgebra F (Fin k))
    (hs : ∀n w,w∉S → (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w=0) :
    FreeAlgebra (Germ l F) (Fin k) :=
  freeCoefficientMap (Germ.coeRingHom l) (freeFamilyPolynomial S p hs)

theorem freeGermPolynomial_coeff (l : Filter ι) (S : Finset (List (Fin k)))
    (p : ι → FreeAlgebra F (Fin k)) (hs) (w : List (Fin k)) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeGermPolynomial l S p hs)) w=
      ((fun n=>(FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w):Germ l F) := by
  rw [freeGermPolynomial,freeCoefficientMap_coeff,freeFamilyPolynomial_coeff]
  rfl

theorem freeGermPolynomial_ne_zero (l : Filter ι) [l.NeBot]
    (S : Finset (List (Fin k))) (p : ι → FreeAlgebra F (Fin k)) (hs)
    (hp : ∀n,p n≠0) : freeGermPolynomial l S p hs≠0 := by
  intro hz
  have hw (w : List (Fin k)) : ∀ᶠn in l,(FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w=0 := by
    apply Germ.coe_eq.mp
    have hh := congrArg (fun r:FreeAlgebra (Germ l F) (Fin k)=>
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid r) w) hz
    simpa only [freeGermPolynomial_coeff,map_zero,Finsupp.zero_apply] using hh
  have hall := (S.eventually_all).mpr (fun w _=>hw w)
  obtain ⟨n,hn⟩ := hall.exists
  apply hp n
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  by_cases hws : w∈S
  · simpa using hn w hws
  · simpa using hs n w hws

theorem freeGermPolynomial_eventually_constant (l : Filter ι) [l.NeBot]
    (S : Finset (List (Fin k))) (p : ι → FreeAlgebra F (Fin k)) (hs)
    (hconst : ∀w:List (Fin k),∃c:F,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (freeGermPolynomial l S p hs)) w=Germ.const c) :
    ∃q:FreeAlgebra F (Fin k),∀ᶠn in l,p n=q := by
  classical
  choose c hc using hconst
  have hw (w : List (Fin k)) : ∀ᶠn in l,
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (p n)) w=c w := by
    apply Germ.coe_eq.mp
    simpa only [freeGermPolynomial_coeff] using hc w
  have hall := (S.eventually_all).mpr (fun w _=>hw w)
  obtain ⟨n₀,hn₀⟩ := hall.exists
  refine ⟨p n₀,hall.mono ?_⟩
  intro n hn
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  by_cases hws : w∈S
  · exact (hn w hws).trans (hn₀ w hws).symm
  · rw [hs n w hws,hs n₀ w hws]

theorem freeGermPolynomial_intertwines (l : Filter ι)
    (p : FreeAlgebra F (Fin k)) (S T : Finset (List (Fin k)))
    (a q : ι→FreeAlgebra F (Fin k)) (ha) (hq)
    (hrel : ∀n,p*a n=a n*q n) :
    freeCoefficientMap ((Germ.coeRingHom l).comp (Pi.constRingHom ι F)) p*
      freeGermPolynomial l S a ha=
      freeGermPolynomial l S a ha*freeGermPolynomial l T q hq := by
  have hfamily : freeCoefficientMap (Pi.constRingHom ι F) p*freeFamilyPolynomial S a ha=
      freeFamilyPolynomial S a ha*freeFamilyPolynomial T q hq := by
    apply freeFamilyPolynomial_ext
    intro n
    simp only [map_mul,freeFamilyPolynomial_eval,freeCoefficientMap_comp]
    have he : (Pi.evalRingHom (fun _ : ι=>F) n).comp (Pi.constRingHom ι F)=RingHom.id F := rfl
    rw [he,freeCoefficientMap_id]
    exact hrel n
  have hh := congrArg (freeCoefficientMap (Germ.coeRingHom l)) hfamily
  simpa only [map_mul,freeCoefficientMap_comp,freeGermPolynomial] using hh

end Families

/-- The fixed finite word set containing every polynomial of degree at most
`n`; repeated letters and the empty word are included. -/
def boundedFreeWords (k : ℕ) : ℕ→Finset (List (Fin k))
  | 0 => {[]}
  | n+1 => {[]} ∪ Finset.univ.biUnion (fun i:Fin k => (boundedFreeWords k n).image (List.cons i))

theorem mem_boundedFreeWords (n : ℕ) (w : List (Fin k)) :
    w∈boundedFreeWords k n ↔ w.length≤n := by
  induction n generalizing w with
  | zero => simp [boundedFreeWords]
  | succ n ih =>
    cases w with
    | nil => simp [boundedFreeWords]
    | cons i w => simp [boundedFreeWords,ih]

theorem coefficients_support_boundedFreeWords {F : Type*} [Field F]
    (p : FreeAlgebra F (Fin k)) (n : ℕ) (hp : freeDegree p≤n)
    (w : List (Fin k)) (hw : w∉boundedFreeWords k n) : freeCoefficients p w=0 := by
  apply freeCoefficients_eq_zero_of_degree_lt
  have hh := mt (mem_boundedFreeWords n w).mpr hw
  omega

end PolynomialWigner.FreeField
