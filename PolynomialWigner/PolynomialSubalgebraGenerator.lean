import PolynomialWigner.PolynomialSubalgebraMinpoly
import PolynomialWigner.PolynomialDifferenceDivisor

/-! A genuine coefficient of the minimal polynomial produces a common
polynomial-composition generator. The proof uses symmetry of the bivariate
gcd rather than assuming a transcendence-degree or Lüroth statement. -/
noncomputable section
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [Field K]

/-- The leading coefficient of a nonconstant polynomial difference is a
constant unit in the coefficient polynomial ring. -/
theorem bivariate_difference_leadingCoeff_isUnit (p : Polynomial K)
    (hp : 0<p.natDegree) : IsUnit (p.map C-C p).leadingCoeff := by
  have hp0 : p≠0 := by intro hz; simp [hz] at hp
  rw [leadingCoeff_sub_of_degree_lt]
  · rw [leadingCoeff_map]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)).map C
  · apply lt_of_le_of_lt degree_C_le
    rw [degree_map_eq_of_injective C_injective,degree_eq_natDegree hp0]
    exact_mod_cast hp

/-- An integrally closed nontrivial polynomial subalgebra contains an actual
positive-degree h whose polynomial difference generates every difference. -/
theorem exists_subalgebra_difference_generator
    (S : Subalgebra K (Polynomial K)) [IsIntegrallyClosed S]
    (p : Polynomial K) (hp : p∈S) (hd : 0<p.natDegree) :
    ∃h : Polynomial K,h∈S ∧ 0<h.natDegree ∧
      ∀q∈S,h.map C-C h ∣ q.map C-C q := by
  have hx := isIntegral_X_of_nonconstant_member S p hp hd
  have hmonic := subalgebraMinpoly_monic S hx
  have hdiv := subalgebraMinpoly_dvd_difference S hx
  obtain ⟨i,hi,hile⟩ := bivariate_difference_gcd_coefficient (S:Set (Polynomial K))
    (subalgebraMinpoly S) hmonic.ne_zero hdiv (subalgebraMinpoly_greatest S)
  let h := (subalgebraMinpoly S).coeff i
  have hmem : h∈S := subalgebraMinpoly_coeff_mem S i
  have hassoc : Associated (subalgebraMinpoly S) (h.map C-C h) := by
    apply associated_of_dvd_of_natDegree_le_of_leadingCoeff (hdiv h hmem)
    · simpa only [natDegree_sub_C,natDegree_map] using hile
    · exact (bivariate_difference_leadingCoeff_isUnit h hi).dvd
  refine ⟨h,hmem,hi,?_⟩
  intro q hq
  exact (hassoc.dvd').trans (hdiv q hq)

end PolynomialWigner
