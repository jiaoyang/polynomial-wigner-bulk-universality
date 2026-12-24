import PolynomialWigner.PolynomialBivariateSwap
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! The minimal polynomial of X over an integrally closed polynomial
subalgebra is the genuine greatest common divisor of its differences.
This constructs the polynomial used in the polynomial Lüroth argument. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
open Polynomial
variable {K : Type*} [Field K]

/-- A polynomial relation over a subalgebra, with the actual member as its
constant term. -/
def subalgebraDifference (S : Subalgebra K (Polynomial K))
    (q : Polynomial K) (hq : q ∈ S) : Polynomial S :=
  q.map (algebraMap K S) - C ⟨q,hq⟩

@[simp] theorem subalgebraDifference_map (S : Subalgebra K (Polynomial K))
    (q : Polynomial K) (hq : q ∈ S) :
    (subalgebraDifference S q hq).map S.val.toRingHom = q.map C-C q := by
  simp [subalgebraDifference,map_sub,map_map]

@[simp] theorem subalgebraDifference_aeval (S : Subalgebra K (Polynomial K))
    (q : Polynomial K) (hq : q ∈ S) :
    aeval (X : Polynomial K) (subalgebraDifference S q hq)=0 := by
  rw [aeval_def,←eval_map]
  change (map S.val.toRingHom (subalgebraDifference S q hq)).eval X=0
  rw [subalgebraDifference_map,eval_sub,eval_map,eval₂_C_X,eval_C,sub_self]

theorem subalgebraDifference_monic (S : Subalgebra K (Polynomial K))
    (q : Polynomial K) (hq : q ∈ S) (hm : q.Monic) (hd : 0<q.natDegree) :
    (subalgebraDifference S q hq).Monic := by
  apply (hm.map _).sub_of_left
  apply lt_of_le_of_lt degree_C_le
  rw [degree_map_eq_of_injective (algebraMap K S).injective,degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

/-- A nonconstant polynomial in S makes the original indeterminate integral
 over S; the witness is the normalized polynomial difference. -/
theorem isIntegral_X_of_nonconstant_member (S : Subalgebra K (Polynomial K))
    (p : Polynomial K) (hp : p ∈ S) (hd : 0<p.natDegree) :
    IsIntegral S (X : Polynomial K) := by
  have hp0 : p≠0 := by intro hz; simp [hz] at hd
  let q := p * C p.leadingCoeff⁻¹
  have hq : q ∈ S := S.mul_mem hp (S.algebraMap_mem _)
  have hqm : q.Monic := monic_mul_leadingCoeff_inv hp0
  have hqd : 0<q.natDegree := by
    dsimp [q]
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))]
    exact hd
  exact ⟨subalgebraDifference S q hq,
    subalgebraDifference_monic S q hq hqm hqd,subalgebraDifference_aeval S q hq⟩

/-- The actual mapped minimal polynomial. Its coefficients already belong to
S, which is the key integral-closedness input in polynomial Lüroth. -/
def subalgebraMinpoly (S : Subalgebra K (Polynomial K)) : Polynomial (Polynomial K) :=
  (minpoly S (X : Polynomial K)).map S.val.toRingHom

@[simp] theorem subalgebraMinpoly_coeff_mem (S : Subalgebra K (Polynomial K)) (i : ℕ) :
    (subalgebraMinpoly S).coeff i ∈ S := by
  simp only [subalgebraMinpoly,coeff_map]
  exact ((minpoly S (X : Polynomial K)).coeff i).property

theorem subalgebraMinpoly_monic (S : Subalgebra K (Polynomial K))
    (hx : IsIntegral S (X : Polynomial K)) : (subalgebraMinpoly S).Monic :=
  (minpoly.monic hx).map _

@[simp] theorem subalgebraMinpoly_eval (S : Subalgebra K (Polynomial K)) :
    (subalgebraMinpoly S).eval (X : Polynomial K)=0 := by
  simpa only [aeval_def,←eval_map] using minpoly.aeval S (X : Polynomial K)

theorem subalgebraMinpoly_dvd_difference (S : Subalgebra K (Polynomial K))
    [IsIntegrallyClosed S] (hx : IsIntegral S (X : Polynomial K))
    (q : Polynomial K) (hq : q ∈ S) :
    subalgebraMinpoly S ∣ q.map C-C q := by
  have hd := minpoly.isIntegrallyClosed_dvd hx (subalgebraDifference_aeval S q hq)
  have hm := map_dvd S.val.toRingHom hd
  simpa only [subalgebraMinpoly,subalgebraDifference_map] using hm

/-- Any common divisor of the differences of the coefficients divides a
polynomial that vanishes under the substitution Y=X. -/
theorem dvd_of_dvd_coefficient_differences
    (g h : Polynomial (Polynomial K)) (heval : g.eval (X : Polynomial K)=0)
    (hcoeff : ∀i,h ∣ (g.coeff i).map C-C (g.coeff i)) : h ∣ g := by
  classical
  have he : (∑i∈g.support, (g.coeff i).map C * X^i)=0 := by
    have hh := congrArg (Polynomial.map C) heval
    simpa only [eval_eq_sum,Polynomial.sum,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_X,Polynomial.map_zero] using hh
  have hg : g = ∑i∈g.support, (C (g.coeff i)-(g.coeff i).map C)*X^i := by
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib,he,sub_zero]
    exact (sum_C_mul_X_pow_eq g).symm
  rw [hg]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  simpa only [neg_sub] using (hcoeff i).neg_right

/-- The mapped minimal polynomial is a greatest common divisor in the
bivariate polynomial ring, with no fraction-field gcd hypothesis. -/
theorem subalgebraMinpoly_greatest (S : Subalgebra K (Polynomial K))
    (h : Polynomial (Polynomial K))
    (hd : ∀q∈S,h ∣ q.map C-C q) : h ∣ subalgebraMinpoly S := by
  apply dvd_of_dvd_coefficient_differences _ _ (subalgebraMinpoly_eval S)
  intro i
  exact hd _ (subalgebraMinpoly_coeff_mem S i)

end PolynomialWigner
