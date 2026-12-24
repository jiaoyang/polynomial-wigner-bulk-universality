import PolynomialWigner.FreeCoprimeSpecialization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div

/-! Polynomial scalar-extension factorization over the complex free algebra.
Roots of a scalar denominator are assigned to one of the two factors by the
domain property. The argument is literal finite polynomial division. -/
noncomputable section
namespace PolynomialWigner.FreeField
open Polynomial
variable {k : ℕ}

def freeParameterEval (z : ℂ) : Polynomial (NCPolynomial k) →+* NCPolynomial k :=
  Polynomial.eval₂RingHom' (RingHom.id _) (algebraMap ℂ _ z)
    (fun a=>Algebra.commute_algebraMap_right z a)

@[simp] theorem freeParameterEval_C (z : ℂ) (a : NCPolynomial k) :
    freeParameterEval z (C a)=a := by simp [freeParameterEval,eval₂RingHom']

@[simp] theorem freeParameterEval_X (z : ℂ) :
    freeParameterEval (k:=k) z X=algebraMap ℂ _ z := by simp [freeParameterEval,eval₂RingHom']

theorem freeParameter_root_division (a : Polynomial (NCPolynomial k)) (z : ℂ)
    (ha : freeParameterEval z a=0) :
    ∃b : Polynomial (NCPolynomial k), a=(X-C (algebraMap ℂ _ z))*b := by
  let l : Polynomial (NCPolynomial k) := X-C (algebraMap ℂ _ z)
  have hl : l.Monic := monic_X_sub_C _
  have hroot : freeParameterEval z l=0 := by simp [l]
  have hr : freeParameterEval z (a%ₘl)=0 := by
    rw [modByMonic_eq_sub_mul_div a hl,map_sub,map_mul,hroot,zero_mul,sub_zero,ha]
  have hdeg : (a%ₘl).degree≤0 := by
    have h := degree_modByMonic_lt a hl
    rw [show l.degree=1 from degree_X_sub_C _] at h
    revert h
    cases (a%ₘl).degree
    · exact fun _=>bot_le
    · exact fun h=>WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h))
  have hz : a%ₘl=0 := by
    have he := eq_C_of_degree_le_zero hdeg
    rw [he,freeParameterEval_C] at hr
    rw [he,hr,map_zero]
  exact ⟨a/ₘl,by simpa [hz] using (modByMonic_add_div a hl).symm⟩

theorem freeParameterEval_map (f : Polynomial ℂ) (z : ℂ) :
    freeParameterEval (k:=k) z (f.map (algebraMap ℂ _))=algebraMap ℂ _ (f.eval z) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add,hp,hq]
  | monomial n c =>
    rw [map_monomial,←C_mul_X_pow_eq_monomial,map_mul,map_pow]
    simp [eval_monomial,map_mul,map_pow]

/-- Scalar polynomials in the central parameter commute with every polynomial
having free-polynomial coefficients. -/
theorem freeScalarPolynomial_commute (f : Polynomial ℂ) (a : Polynomial (NCPolynomial k)) :
    Commute (f.map (algebraMap ℂ _)) a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.map_add] using hp.add_left hq
  | monomial n c =>
    rw [map_monomial,←C_mul_X_pow_eq_monomial]
    apply Commute.mul_left
    · change C (algebraMap ℂ _ c)*a=a*C (algebraMap ℂ _ c)
      ext m
      simp only [coeff_C_mul,coeff_mul_C]
      exact Algebra.commutes c (a.coeff m)
    · exact (Polynomial.commute_X a).pow_left n

/-- A factor of a scalar polynomial times a constant free polynomial is a
scalar polynomial times a constant free polynomial. This is the polynomial
form of one-inertia under rational-function scalar extension. -/
theorem freeScalarPolynomial_factorization (f : Polynomial ℂ) (hf : f≠0)
    (c : NCPolynomial k) (hc : c≠0)
    (A B : Polynomial (NCPolynomial k))
    (hrel : A*B=f.map (algebraMap ℂ _)*C c) :
    ∃g h : Polynomial ℂ, ∃a b : NCPolynomial k,
      A=g.map (algebraMap ℂ _)*C a ∧ B=h.map (algebraMap ℂ _)*C b := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f A B with
  | h n ih =>
    have hprod : A*B≠0 := by
      rw [hrel]
      exact mul_ne_zero (Polynomial.map_ne_zero hf) (by simpa using hc)
    have hA : A≠0 := left_ne_zero_of_mul hprod
    have hB : B≠0 := right_ne_zero_of_mul hprod
    by_cases hnzero : n=0
    · have hfn : f.natDegree=0 := hn.trans hnzero
      have hfc := Polynomial.eq_C_of_natDegree_eq_zero hfn
      have hdegrees : A.natDegree+B.natDegree=0 := by
        rw [←natDegree_mul hA hB,hrel,hfc,Polynomial.map_C,←C_mul,natDegree_C]
      refine ⟨1,1,A.coeff 0,B.coeff 0,?_,?_⟩
      · simpa using Polynomial.eq_C_of_natDegree_eq_zero (show A.natDegree=0 by omega)
      · simpa using Polynomial.eq_C_of_natDegree_eq_zero (show B.natDegree=0 by omega)
    have hfd : f.degree≠0 := ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hfd
    obtain ⟨f',hff⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hf' : f'≠0 := by intro hz'; apply hf; simp [hff,hz']
    have hsmall : f'.natDegree<n := by
      have hh := natDegree_mul (X_sub_C_ne_zero z) hf'
      rw [←hff,natDegree_X_sub_C,hn] at hh
      omega
    let l : Polynomial (NCPolynomial k) := X-C (algebraMap ℂ _ z)
    have hlmap : (X-C z).map (algebraMap ℂ (NCPolynomial k))=l := by simp [l]
    have hl : l≠0 := X_sub_C_ne_zero _
    have hroot : freeParameterEval z A*freeParameterEval z B=0 := by
      rw [←map_mul,hrel,map_mul,freeParameterEval_map]
      change algebraMap ℂ _ (f.eval z)*_=0
      rw [show f.eval z=0 from hz,map_zero,zero_mul]
    rcases mul_eq_zero.mp hroot with hrootA|hrootB
    · obtain ⟨A',hAA⟩ := freeParameter_root_division A z hrootA
      have hrel' : A'*B=f'.map (algebraMap ℂ _)*C c := by
        apply mul_left_cancel₀ hl
        calc
          _ = A*B := by rw [←mul_assoc,hAA]
          _ = l*(f'.map (algebraMap ℂ _)*C c) := by
            rw [hrel,hff,Polynomial.map_mul,hlmap,mul_assoc]
      obtain ⟨g,h,a,b,hg,hh⟩ := ih f'.natDegree hsmall f' hf' A' B hrel' rfl
      refine ⟨(X-C z)*g,h,a,b,?_,hh⟩
      rw [Polynomial.map_mul,hlmap,mul_assoc,←hg]
      exact hAA
    · obtain ⟨B',hBB⟩ := freeParameter_root_division B z hrootB
      have hcomm : A*l=l*A := (hlmap ▸ (freeScalarPolynomial_commute (X-C z) A).eq).symm
      have hrel' : A*B'=f'.map (algebraMap ℂ _)*C c := by
        apply mul_left_cancel₀ hl
        calc
          _ = A*B := by rw [←mul_assoc,←hcomm,mul_assoc,hBB]
          _ = l*(f'.map (algebraMap ℂ _)*C c) := by
            rw [hrel,hff,Polynomial.map_mul,hlmap,mul_assoc]
      obtain ⟨g,h,a,b,hg,hh⟩ := ih f'.natDegree hsmall f' hf' A B' hrel' rfl
      refine ⟨g,(X-C z)*h,a,b,hg,?_⟩
      rw [Polynomial.map_mul,hlmap,mul_assoc,←hh]
      exact hBB

end PolynomialWigner.FreeField
