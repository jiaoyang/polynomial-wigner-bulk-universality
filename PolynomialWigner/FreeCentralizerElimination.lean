import PolynomialWigner.FreeCentralizerProjection

/-! Elimination inside a centralizer: every nonzero commuting divisor divides
a nonzero univariate polynomial in the defining element. This is proved from
the explicit dependence relation, stripping its first nonzero power. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
variable {k : ℕ}
set_option maxHeartbeats 800000

def finiteCoefficientPolynomial {m : ℕ} (c : Fin m→ℂ) : Polynomial ℂ :=
  ∑i,Polynomial.monomial i.val (c i)

lemma finiteCoefficientPolynomial_coeff {m : ℕ} (c : Fin m→ℂ) (j : Fin m) :
    (finiteCoefficientPolynomial c).coeff j.val=c j := by
  classical
  simp only [finiteCoefficientPolynomial,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    exact if_neg (fun h=>hij (Fin.ext h))
  · simp

lemma finiteCoefficientPolynomial_aeval {m : ℕ} (c : Fin m→ℂ) (p : NCPolynomial k) :
    Polynomial.aeval p (finiteCoefficientPolynomial c)=∑i,c i•p^i.val := by
  simp only [finiteCoefficientPolynomial,map_sum,Polynomial.aeval_monomial,Algebra.smul_def]

private lemma strip_power_relation (p q : NCPolynomial k) (hq : q≠0)
    (hcomm : p*q=q*p) :
    ∀m : ℕ,∀a : Fin m→Polynomial ℂ,(∃i,a i≠0) →
      (∑i,Polynomial.aeval p (a i)*q^i.val)=0 →
      ∃A : Polynomial ℂ,A≠0 ∧ ∃r : NCPolynomial k,Polynomial.aeval p A=q*r := by
  intro m
  induction m with
  | zero => intro a ha; obtain ⟨i,hi⟩ := ha; exact Fin.elim0 i
  | succ m ih =>
    intro a ha hrel
    let T : NCPolynomial k := ∑i : Fin m,Polynomial.aeval p (a i.succ)*q^i.val
    have hca (i : Fin (m+1)) : Polynomial.aeval p (a i)*q=q*Polynomial.aeval p (a i) := by
      have hh := aeval_mem_subalgebra (freeCentralizer q) p
        ((mem_freeCentralizer q p).mpr hcomm.symm) (a i)
      exact ((mem_freeCentralizer q _).mp hh).symm
    have hsplit : Polynomial.aeval p (a 0)+q*T=0 := by
      rw [Fin.sum_univ_succ] at hrel
      simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ'] at hrel
      have he (i : Fin m) : Polynomial.aeval p (a i.succ)*(q*q^i.val)=
          q*(Polynomial.aeval p (a i.succ)*q^i.val) := by
        rw [←mul_assoc,hca,mul_assoc]
      simpa only [T,Finset.mul_sum,he] using hrel
    by_cases ha0 : a 0=0
    · have hT : T=0 := by
        rw [ha0,map_zero,zero_add] at hsplit
        exact (mul_eq_zero.mp hsplit).resolve_left hq
      apply ih (fun i=>a i.succ) ?_ hT
      obtain ⟨i,hi⟩ := ha
      cases i using Fin.cases with
      | zero => exact (hi ha0).elim
      | succ i => exact ⟨i,hi⟩
    · refine ⟨a 0,ha0,-T,?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left hsplit

/-- A genuine elimination statement in the literal free algebra. It is the
constant-term consequence of algebraic dependence and domain cancellation. -/
theorem commuting_divides_univariate (p q : NCPolynomial k) (hp : Nonconstant p)
    (hq : q≠0) (hcomm : p*q=q*p) :
    ∃A : Polynomial ℂ,A≠0 ∧ ∃r : NCPolynomial k,
      p*r=r*p ∧ Polynomial.aeval p A=q*r := by
  classical
  let m := freeDegree p+freeDegree q+2
  obtain ⟨c,hc,hrel⟩ := commuting_freePolynomials_algebraic_relation p q hp hcomm
  let a (j : Fin m) : Polynomial ℂ := finiteCoefficientPolynomial (fun i=>c i j)
  have ha : ∃j,a j≠0 := by
    obtain ⟨i,j,hij⟩ := hc
    refine ⟨j,?_⟩
    intro hz
    have hh := congrArg (fun f : Polynomial ℂ=>f.coeff i.val) hz
    dsimp [a] at hh
    rw [finiteCoefficientPolynomial_coeff] at hh
    exact hij (by simpa using hh)
  have hrelation : (∑j,Polynomial.aeval p (a j)*q^j.val)=0 := by
    simp only [a,finiteCoefficientPolynomial_aeval,Finset.sum_mul,smul_mul_assoc]
    rw [Finset.sum_comm]
    exact hrel
  obtain ⟨A,hA,r,hr⟩ := strip_power_relation p q hq hcomm m a ha hrelation
  refine ⟨A,hA,r,?_,hr⟩
  have hap : p*Polynomial.aeval p A=Polynomial.aeval p A*p := by
    have hh := aeval_mem_subalgebra (freeCentralizer p) p
      ((mem_freeCentralizer p p).mpr rfl) A
    exact (mem_freeCentralizer p _).mp hh
  apply mul_left_cancel₀ hq
  calc
    q*(p*r)=(p*q)*r := by rw [hcomm,mul_assoc]
    _ = p*(q*r) := mul_assoc _ _ _
    _ = p*Polynomial.aeval p A := by rw [hr]
    _ = Polynomial.aeval p A*p := hap
    _ = q*(r*p) := by rw [hr,mul_assoc]

end PolynomialWigner
