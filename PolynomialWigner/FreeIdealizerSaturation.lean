import PolynomialWigner.FreeParameterCoprime

/-! Saturation of principal right idealizers in the complex free algebra.
This is proved from the two-term algorithm and scalar-parameter specialization;
no distributive-factor-lattice or free-field theorem is assumed. -/
noncomputable section
namespace PolynomialWigner.FreeField
variable {k : ℕ}

/-- If a right multiple of `b*e` lies in the principal right ideal generated
by nonzero `e`, then `b*e` itself lies in that ideal. This self-similarity case
of strong DFL is sufficient to prove centralizer integral closedness. -/
theorem freePolynomial_right_idealizer_saturated
    (e b c d : NCPolynomial k) (he : e≠0) (hc : c≠0)
    (hrel : b*e*c=e*d) : ∃r : NCPolynomial k, b*e=e*r := by
  by_cases hb : b=0
  · exact ⟨0,by simp [hb]⟩
  have hd : d≠0 := by
    intro hz
    apply mul_ne_zero (mul_ne_zero hb he) hc
    rw [hrel,hz,mul_zero]
  obtain ⟨d₀,c₀,l,m,hd₀,hc₀,hrel₀,hcop,hgen⟩ :=
    freePolynomial_right_syzygy e (b*e) d c he (mul_ne_zero hb he) hd hc hrel.symm
  obtain ⟨s,hsc⟩ := freePolynomial_idealizer_reduced e b c₀ d₀ he hc₀ m l
    (by simpa only [add_comm] using hcop) hrel₀.symm
  have hcs : c₀*s=1 := by
    apply mul_right_cancel₀ hc₀
    rw [mul_assoc,hsc,mul_one,one_mul]
  refine ⟨d₀*s,?_⟩
  calc
    b*e=(b*e*c₀)*s := by rw [mul_assoc (b*e),hcs,mul_one]
    _ = (e*d₀)*s := by rw [hrel₀]
    _ = e*(d₀*s) := mul_assoc _ _ _

end PolynomialWigner.FreeField
