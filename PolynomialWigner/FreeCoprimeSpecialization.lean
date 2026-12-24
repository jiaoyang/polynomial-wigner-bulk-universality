import PolynomialWigner.FreeFieldSyzygy
import Mathlib.Algebra.Polynomial.Inductions

/-! Specialization of coprime polynomial relations in a free algebra. A scalar
denominator may vanish at the specialization point; repeated exact division by
the central parameter removes that zero. This proves the specialization step
in the strong DFL argument, including the singular-denominator case. -/
noncomputable section
namespace PolynomialWigner.FreeField
variable {F : Type*} [Field F] {k : ℕ}
open Polynomial

private lemma X_mul_divX_of_coeff_zero {R : Type*} [Ring R]
    (p : Polynomial R) (hp : p.coeff 0=0) : X*p.divX=p := by
  simpa [hp] using p.X_mul_divX_add

/-- A polynomial-family relation with a scalar Bézout denominator specializes
to a left-comaximal pair, provided the opposite factors are right-comaximal
and the specialized pair is nonzero. -/
theorem freePolynomial_coprime_specialization
    (a b c d : Polynomial (FreeAlgebra F (Fin k)))
    (hrel : a*b=c*d)
    (u v : FreeAlgebra F (Fin k)) (hcop : a.coeff 0*u+c.coeff 0*v=1)
    (hnonzero : b.coeff 0≠0 ∨ d.coeff 0≠0)
    (p q : Polynomial (FreeAlgebra F (Fin k))) (f : Polynomial F) (hf : f≠0)
    (hgeneric : p*b-q*d=f.map (algebraMap F (FreeAlgebra F (Fin k)))) :
    ∃s t : FreeAlgebra F (Fin k), s*b.coeff 0+t*d.coeff 0=1 := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing p q f with
  | h n ih =>
    have hrel₀ : a.coeff 0*b.coeff 0=c.coeff 0*d.coeff 0 := by
      simpa only [mul_coeff_zero] using congrArg (fun P=>P.coeff 0) hrel
    have hgeneric₀ : p.coeff 0*b.coeff 0-q.coeff 0*d.coeff 0=
        algebraMap F (FreeAlgebra F (Fin k)) (f.coeff 0) := by
      simpa only [coeff_sub,mul_coeff_zero,coeff_map] using congrArg (fun P=>P.coeff 0) hgeneric
    by_cases hz : f.coeff 0=0
    · have hpq : p.coeff 0*b.coeff 0=q.coeff 0*d.coeff 0 :=
        sub_eq_zero.mp (by simpa [hz] using hgeneric₀)
      obtain ⟨r,hrp,hrq⟩ := right_comaximal_relation_universal_of_ne_zero_pair
        (a.coeff 0) (c.coeff 0) (b.coeff 0) (d.coeff 0) u v
        hnonzero hrel₀ hcop (p.coeff 0) (q.coeff 0) hpq
      let P := p-C r*a
      let Q := q-C r*c
      have hP : P.coeff 0=0 := by simp [P,mul_coeff_zero,hrp]
      have hQ : Q.coeff 0=0 := by simp [Q,mul_coeff_zero,hrq]
      have hnew : P*b-Q*d=f.map (algebraMap F (FreeAlgebra F (Fin k))) := by
        dsimp [P,Q]
        calc
          _ = (p*b-q*d)-C r*(a*b-c*d) := by
            simp only [sub_mul,mul_sub,mul_assoc]
            abel
          _ = _ := by rw [hrel,sub_self,mul_zero,sub_zero,hgeneric]
      have hnew' : P.divX*b-Q.divX*d=
          f.divX.map (algebraMap F (FreeAlgebra F (Fin k))) := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R:=FreeAlgebra F (Fin k)))
        calc
          _ = (X*P.divX)*b-(X*Q.divX)*d := by simp only [mul_sub,mul_assoc]
          _ = P*b-Q*d := by rw [X_mul_divX_of_coeff_zero P hP,X_mul_divX_of_coeff_zero Q hQ]
          _ = f.map (algebraMap F (FreeAlgebra F (Fin k))) := hnew
          _ = X*(f.divX.map (algebraMap F (FreeAlgebra F (Fin k)))) := by
            simpa only [Polynomial.map_mul,Polynomial.map_X] using
              congrArg (fun g : Polynomial F=>g.map (algebraMap F (FreeAlgebra F (Fin k))))
                (X_mul_divX_of_coeff_zero f hz).symm
      have hf' : f.divX≠0 := by
        intro hzero
        apply hf
        rw [←X_mul_divX_of_coeff_zero f hz,hzero,mul_zero]
      have hnpos : 0<f.natDegree := by
        by_contra hdegree
        have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hdegree)
        apply hf
        simpa [hz] using hc
      exact ih f.divX.natDegree (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
        P.divX Q.divX f.divX hf' hnew' rfl
    · refine ⟨(f.coeff 0)⁻¹•p.coeff 0,-((f.coeff 0)⁻¹•q.coeff 0),?_⟩
      calc
        _ = (f.coeff 0)⁻¹•(p.coeff 0*b.coeff 0-q.coeff 0*d.coeff 0) := by
          simp [smul_sub,smul_mul_assoc,sub_eq_add_neg]
        _ = (f.coeff 0)⁻¹•algebraMap F (FreeAlgebra F (Fin k)) (f.coeff 0) := by rw [hgeneric₀]
        _ = 1 := by rw [Algebra.smul_def,←map_mul,inv_mul_cancel₀ hz,map_one]

end PolynomialWigner.FreeField
