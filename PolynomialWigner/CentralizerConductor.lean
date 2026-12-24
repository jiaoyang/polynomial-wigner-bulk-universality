import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! A finite conductor for an integral element in a fraction field. Actual
finite generation of A[x] and common denominators produce a nonzero finitely
generated ideal of A preserved by multiplication by x. No normality is used. -/
noncomputable section
open scoped BigOperators nonZeroDivisors
namespace PolynomialWigner
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]

/-- One nonzero denominator clears a whole finitely generated submodule,
not just its chosen finite generating set. -/
theorem fg_submodule_common_denominator (L : Submodule A K) (hL : L.FG) :
    ∃c : A,c≠0 ∧ ∀z∈L,∃a : A,algebraMap A K a=c • z := by
  classical
  obtain ⟨s,hs⟩ := hL
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finset A⁰ s
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp c.property,?_⟩
  intro z hz
  rw [←hs] at hz
  have hzint : IsLocalization.IsInteger A ((c:A) • z) := by
    induction hz using Submodule.span_induction with
    | mem z hz => exact hc z hz
    | zero => simpa only [smul_zero] using (IsLocalization.isInteger_zero (R:=A) (S:=K))
    | add z w hz hw ihz ihw =>
      simpa only [smul_add] using IsLocalization.isInteger_add ihz ihw
    | smul a z hz ih =>
      simpa only [smul_comm (c:A) a z] using IsLocalization.isInteger_smul (a:=a) ih
  exact hzint

/-- The denominator-scaled algebra A[x], pulled back into A, is an actual
finitely generated nonzero ideal invariant under multiplication by x. -/
theorem integral_fraction_exists_invariant_ideal (x : K) (hx : IsIntegral A x) :
    ∃I : Ideal A,I.FG ∧ ∃c : A,c∈I ∧ c≠0 ∧
      (∀a∈I,algebraMap A K a / algebraMap A K c ∈ Algebra.adjoin A {x}) ∧
      (∀a∈I,∃b∈I,algebraMap A K b=x*algebraMap A K a) := by
  let L := (Algebra.adjoin A {x}).toSubmodule
  obtain ⟨c,hc,hclear⟩ := fg_submodule_common_denominator L hx.fg_adjoin_singleton
  let f : K →ₗ[A] K := c • LinearMap.id
  let J := L.map f
  let e : A →ₗ[A] K := Algebra.linearMap A K
  let I : Ideal A := J.comap e
  have hJrange : J≤LinearMap.range e := by
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨a,ha⟩ := hclear z hz
    exact ⟨a,ha⟩
  have hmap : Submodule.map e I=J := by
    dsimp only [I]
    rw [Submodule.map_comap_eq,inf_eq_right.mpr hJrange]
  have hIfg : I.FG := by
    apply Submodule.fg_of_fg_map_injective e (IsFractionRing.injective A K)
    rw [hmap]
    exact hx.fg_adjoin_singleton.map f
  have hcI : c∈I := by
    change algebraMap A K c∈J
    refine ⟨1,Subalgebra.one_mem _,?_⟩
    simp [f,Algebra.smul_def]
  refine ⟨I,hIfg,c,hcI,hc,?_,?_⟩
  · intro a ha
    change algebraMap A K a∈J at ha
    obtain ⟨z,hz,hza⟩ := ha
    have heq : algebraMap A K a=algebraMap A K c*z := by
      simpa [f,Algebra.smul_def] using hza.symm
    rw [heq,mul_div_cancel_left₀ z ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc)]
    exact hz
  · intro a ha
    change algebraMap A K a∈J at ha
    obtain ⟨z,hz,hza⟩ := ha
    have hmul : x*algebraMap A K a∈J := by
      refine ⟨x*z,(Algebra.adjoin A {x}).mul_mem
        (Algebra.self_mem_adjoin_singleton A x) hz,?_⟩
      rw [←hza]
      change c • (x*z)=x*(c • z)
      simp only [Algebra.smul_def]
      ring
    obtain ⟨b,hb⟩ := hJrange hmul
    refine ⟨b,?_,hb⟩
    change algebraMap A K b∈J
    change algebraMap A K b=x*algebraMap A K a at hb
    rw [hb]
    exact hmul

/-- A compact idealizer interface: a genuinely nonzero finitely generated
ideal on which the given integral fraction acts. -/
theorem integral_fraction_exists_fg_idealizer (x : K) (hx : IsIntegral A x) :
    ∃I : Ideal A,I.FG ∧ I≠⊥ ∧
      ∀a∈I,∃b∈I,algebraMap A K b=x*algebraMap A K a := by
  obtain ⟨I,hI,c,hc,hc0,hquot,hstable⟩ := integral_fraction_exists_invariant_ideal x hx
  refine ⟨I,hI,?_,hstable⟩
  intro hz
  rw [hz,Ideal.mem_bot] at hc
  exact hc0 hc

end PolynomialWigner
