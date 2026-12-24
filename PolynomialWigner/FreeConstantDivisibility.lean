import PolynomialWigner.FreeRationalFactorization

/-! Descent of divisibility by a constant free-polynomial factor from rational
parameter coefficients to polynomial parameter coefficients. -/
noncomputable section
namespace PolynomialWigner.FreeField
open Polynomial
variable {k : ℕ}

theorem freeScalar_denominator_cancel_right (f : Polynomial ℂ) (hf : f≠0)
    (c : NCPolynomial k) (hc : c≠0) (A B : Polynomial (NCPolynomial k))
    (hrel : A*C c=f.map (algebraMap ℂ _)*B) :
    ∃Q : Polynomial (NCPolynomial k), B=Q*C c := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f A with
  | h n ih =>
    by_cases hnzero : n=0
    · have hfc := eq_C_of_natDegree_eq_zero (hn.trans hnzero)
      have hz : f.coeff 0≠0 := by
        intro hz
        apply hf
        exact hfc.trans (by rw [hz,map_zero])
      refine ⟨(f.coeff 0)⁻¹•A,?_⟩
      have he : A*C c=f.coeff 0•B := by
        rw [hrel,hfc,Polynomial.map_C,coeff_C_zero]
        exact (Algebra.smul_def (f.coeff 0) B).symm
      symm
      calc
        _ = (f.coeff 0)⁻¹•(A*C c) := smul_mul_assoc _ _ _
        _ = (f.coeff 0)⁻¹•(f.coeff 0•B) := by rw [he]
        _ = B := by rw [smul_smul,inv_mul_cancel₀ hz,one_smul]
    have hfd : f.degree≠0 := ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hfd
    obtain ⟨f',hff⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hf' : f'≠0 := by intro hz'; apply hf; simp [hff,hz']
    have hsmall : f'.natDegree<n := by
      have hh := natDegree_mul (X_sub_C_ne_zero z) hf'
      rw [←hff,natDegree_X_sub_C,hn] at hh
      omega
    have hroot : freeParameterEval z A=0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hc
      calc
        freeParameterEval z A*c=freeParameterEval z (A*C c) := by simp
        _ = 0 := by
          rw [hrel,map_mul,freeParameterEval_map,show f.eval z=0 from hz,map_zero,zero_mul]
    obtain ⟨A',hAA⟩ := freeParameter_root_division A z hroot
    have hrel' : A'*C c=f'.map (algebraMap ℂ _)*B := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero (algebraMap ℂ (NCPolynomial k) z))
      calc
        _ = A*C c := by rw [←mul_assoc,hAA]
        _ = _ := by rw [hrel,hff,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,mul_assoc]
    exact ih f'.natDegree hsmall f' hf' A' hrel' rfl

/-- A polynomial family divisible over `ℂ(t)` by a fixed nonzero free
polynomial is already divisible over `ℂ[t]`. -/
theorem freeRational_constant_right_divisibility
    (B : Polynomial (NCPolynomial k)) (c : NCPolynomial k) (hc : c≠0)
    (q : FreeAlgebra (RatFunc ℂ) (Fin k))
    (hrel : freeParameterExtension B=q*freeCoefficientExtension c) :
    ∃Q : Polynomial (NCPolynomial k), B=Q*C c := by
  obtain ⟨f,hf,A,hA⟩ := freeParameterExtension_clear_denominator q
  have hpoly : A*C c=f.map (algebraMap ℂ _)*B := by
    apply freeParameterExtension_injective
    rw [map_mul,hA,freeParameterExtension_C,map_mul,freeParameterExtension_map,hrel,mul_assoc]
  exact freeScalar_denominator_cancel_right f hf c hc A B hpoly

end PolynomialWigner.FreeField
