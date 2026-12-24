import PolynomialWigner.FreeCentralizerGrowth
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Genuine algebraic dependence of commuting free polynomials, obtained by
comparing a quadratic grid of monomials with the proved linear centralizer
growth bound. No centralizer generation or free skew field is assumed. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}

lemma freeDegree_pow_le (p : NCPolynomial k) (n : ℕ) : freeDegree (p^n)≤n*freeDegree p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc
      freeDegree (p^n*p)≤freeDegree (p^n)+freeDegree p := freeDegree_mul_le _ _
      _ ≤n*freeDegree p+freeDegree p := Nat.add_le_add_right ih _
      _ =(n+1)*freeDegree p := by ring

/-- A nonzero literal bivariate coefficient array annihilates any commuting
pair with one nonconstant entry. The rectangular degree is explicitly bounded
by the sum of the two free degrees plus two. -/
theorem commuting_freePolynomials_algebraic_relation (p q : NCPolynomial k)
    (hp : Nonconstant p) (hcomm : p*q=q*p) :
    let m := freeDegree p+freeDegree q+2
    ∃c : Fin m→Fin m→ℂ,(∃i j,c i j≠0) ∧
      ∑i,∑j,c i j•(p^i.val*q^j.val)=0 := by
  classical
  let m := freeDegree p+freeDegree q+2
  let n := (m-1)*(freeDegree p+freeDegree q)
  obtain ⟨B,hcard,hB,hspan⟩ := centralizer_degree_finite_span p hp n
  let W := Submodule.span ℂ (B:Set (NCPolynomial k))
  letI : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ B.finite_toSet
  have hmem (a : Fin m×Fin m) : p^a.1.val*q^a.2.val∈W := by
    apply hspan
    · exact ((Commute.refl p).pow_right a.1.val).mul_right
        ((show Commute p q from hcomm).pow_right a.2.val) |>.eq
    · calc
        freeDegree (p^a.1.val*q^a.2.val)≤freeDegree (p^a.1.val)+freeDegree (q^a.2.val) :=
          freeDegree_mul_le _ _
        _ ≤a.1.val*freeDegree p+a.2.val*freeDegree q :=
          Nat.add_le_add (freeDegree_pow_le _ _) (freeDegree_pow_le _ _)
        _ ≤(m-1)*freeDegree p+(m-1)*freeDegree q := by
          gcongr <;> omega
        _ = n := by dsimp [n]; ring
  have hdep : ¬LinearIndependent ℂ (fun a : Fin m×Fin m =>p^a.1.val*q^a.2.val) := by
    intro hind
    let v : Fin m×Fin m→W := fun a =>⟨p^a.1.val*q^a.2.val,hmem a⟩
    have hlin : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hind
    have hdim := hlin.fintype_card_le_finrank
    have hdimB : Module.finrank ℂ W≤B.card := finrank_span_finset_le_card B
    have hm2 : m*m≤n+1 := by
      simpa only [Fintype.card_prod,Fintype.card_fin] using hdim.trans (hdimB.trans hcard)
    dsimp [n,m] at hm2
    simp only [Nat.add_sub_assoc (by omega : 1≤2),Nat.reduceSub] at hm2
    nlinarith
  obtain ⟨c,hc,⟨a,ha⟩⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨fun i j=>c (i,j),⟨a.1,a.2,ha⟩,?_⟩
  simpa only [Fintype.sum_prod_type] using hc

end PolynomialWigner
