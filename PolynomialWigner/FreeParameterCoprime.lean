import PolynomialWigner.FreeConstantDivisibility

/-! Rational coprimality certificates and polynomial parameter specialization
for the saturated right idealizer property of the free algebra. -/
noncomputable section
namespace PolynomialWigner.FreeField
open Polynomial
variable {k : ℕ}

theorem freeParameter_left_comaximal_denominator
    (A B : Polynomial (NCPolynomial k))
    (p q : FreeAlgebra (RatFunc ℂ) (Fin k))
    (h : p*freeParameterExtension A+q*freeParameterExtension B=1) :
    ∃P Q : Polynomial (NCPolynomial k), ∃f : Polynomial ℂ,
      f≠0 ∧ P*A+Q*B=f.map (algebraMap ℂ _) := by
  obtain ⟨f,hf,P,hP⟩ := freeParameterExtension_clear_denominator p
  obtain ⟨g,hg,Q,hQ⟩ := freeParameterExtension_clear_denominator q
  refine ⟨g.map (algebraMap ℂ _)*P,f.map (algebraMap ℂ _)*Q,f*g,mul_ne_zero hf hg,?_⟩
  apply freeParameterExtension_injective
  simp only [map_add,map_mul,freeParameterExtension_map,hP,hQ]
  let S : Polynomial ℂ →+* FreeAlgebra (RatFunc ℂ) (Fin k) :=
    (algebraMap (RatFunc ℂ) _).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))
  change S g*(S f*p)*freeParameterExtension A+
    S f*(S g*q)*freeParameterExtension B=S f*S g
  have hcomm : S g*S f=S f*S g := by rw [←map_mul,←map_mul,mul_comm]
  calc
    _ = (S g*S f)*(p*freeParameterExtension A)+
        (S f*S g)*(q*freeParameterExtension B) := by simp only [mul_assoc]
    _ = (S f*S g)*(p*freeParameterExtension A+q*freeParameterExtension B) := by
      rw [hcomm,mul_add]
    _ = _ := by rw [h,mul_one]

/-- Coprime constant and linear coefficients force a linear polynomial family
to be coprime to any constant factor with which it has a common left multiple.
The proof uses actual Bézout reduction over `ℂ(t)` and descends the divisor. -/
theorem freeParameter_linear_constant_comaximal
    (c d e : NCPolynomial k) (hc : c≠0) (he : e≠0)
    (u v : NCPolynomial k) (hcop : u*c+v*d=1)
    (x y : FreeAlgebra (RatFunc ℂ) (Fin k)) (hx : x≠0) (hy : y≠0)
    (hrel : x*freeParameterExtension (C d*X+C c)=
      y*freeCoefficientExtension (e*c)) :
    ∃p q : FreeAlgebra (RatFunc ℂ) (Fin k),
      p*freeParameterExtension (C d*X+C c)+q*freeCoefficientExtension (e*c)=1 := by
  let B : Polynomial (NCPolynomial k) := C d*X+C c
  have hB : B≠0 := by
    intro hz
    have hh := congrArg (fun p : Polynomial (NCPolynomial k)=>p.coeff 0) hz
    exact hc (by simpa [B] using hh)
  have hB' : freeParameterExtension B≠0 :=
    (map_ne_zero_iff _ freeParameterExtension_injective).mpr hB
  have hD : freeCoefficientExtension (E:=RatFunc ℂ) (e*c)≠0 :=
    (map_ne_zero_iff _ (freeCoefficientExtension_injective (algebraMap ℂ (RatFunc ℂ)).injective)).mpr
      (mul_ne_zero he hc)
  obtain ⟨δ,U,V,B₁,D₁,hδ,hδeq,hBδ,hDδ⟩ := freePolynomial_left_bezout
    (freeParameterExtension B) (freeCoefficientExtension (e*c)) x y hB' hD hx hy hrel
  obtain ⟨r,s,D₀,δ₀,hr,hs,hD₀,hδ₀,hD₁,hδ'⟩ :=
    freeRational_constant_factorization (e*c) (mul_ne_zero he hc) D₁ δ hDδ.symm
  have hdivide : freeParameterExtension B=
      (B₁*algebraMap (RatFunc ℂ) _ s)*freeCoefficientExtension δ₀ := by
    rw [hBδ,hδ',mul_assoc]
  obtain ⟨Q,hQ⟩ := freeRational_constant_right_divisibility B δ₀ hδ₀ _ hdivide
  have hQc : c=Q.coeff 0*δ₀ := by
    have hh := congrArg (fun p : Polynomial (NCPolynomial k)=>p.coeff 0) hQ
    simpa [B,coeff_mul_C] using hh
  have hQd : d=Q.coeff 1*δ₀ := by
    have hh := congrArg (fun p : Polynomial (NCPolynomial k)=>p.coeff 1) hQ
    simpa [B,coeff_mul_C] using hh
  let L := u*Q.coeff 0+v*Q.coeff 1
  have hL : L*δ₀=1 := by
    dsimp [L]
    rw [add_mul,mul_assoc,mul_assoc,←hQc,←hQd,hcop]
  let l := freeCoefficientExtension (E:=RatFunc ℂ) L*
    algebraMap (RatFunc ℂ) (FreeAlgebra (RatFunc ℂ) (Fin k)) s⁻¹
  have hl : l*δ=1 := by
    dsimp [l]
    rw [hδ',mul_assoc,←mul_assoc (algebraMap (RatFunc ℂ) _ s⁻¹),←map_mul,
      inv_mul_cancel₀ hs,map_one,one_mul,←map_mul,hL,map_one]
  refine ⟨l*U,l*V,?_⟩
  calc
    _ = l*(U*freeParameterExtension B+V*freeCoefficientExtension (e*c)) := by
      simp only [B,mul_add,mul_assoc]
    _ = 1 := by rw [←hδeq,hl]

/-- The reduced self-similarity case of strong DFL. It is the only case
needed for integral closedness of maximal commutative subalgebras. -/
theorem freePolynomial_idealizer_reduced
    (e b c d : NCPolynomial k) (he : e≠0) (hc : c≠0)
    (u v : NCPolynomial k) (hcop : u*c+v*d=1)
    (hrel : b*e*c=e*d) : ∃s : NCPolynomial k, s*c=1 := by
  let A : Polynomial (NCPolynomial k) := C e
  let B : Polynomial (NCPolynomial k) := C d*X+C c
  let C₁ : Polynomial (NCPolynomial k) := C b*X+1
  let D : Polynomial (NCPolynomial k) := C (e*c)
  have hpoly : A*B=C₁*D := by
    dsimp [A,B,C₁,D]
    rw [mul_add,add_mul,one_mul,←mul_assoc,←C_mul,←C_mul]
    rw [mul_assoc (C b), (Polynomial.commute_X (C (e*c))).eq,←mul_assoc,←C_mul]
    rw [←hrel,mul_assoc b e c]
  have hC₁ : C₁≠0 := by
    intro hz
    have hh := congrArg (fun p : Polynomial (NCPolynomial k)=>p.coeff 0) hz
    simpa [C₁] using hh
  have hA : freeParameterExtension A≠0 := by
    apply (map_ne_zero_iff _ freeParameterExtension_injective).mpr
    simpa [A] using he
  have hC' : freeParameterExtension C₁≠0 :=
    (map_ne_zero_iff _ freeParameterExtension_injective).mpr hC₁
  have hparam : freeParameterExtension A*freeParameterExtension B=
      freeParameterExtension C₁*freeCoefficientExtension (e*c) := by
    simpa only [D,map_mul,freeParameterExtension_C] using congrArg freeParameterExtension hpoly
  obtain ⟨p,q,hpq⟩ := freeParameter_linear_constant_comaximal c d e hc he u v hcop
    (freeParameterExtension A) (freeParameterExtension C₁) hA hC' hparam
  obtain ⟨P,Q,f,hf,hPQ⟩ := freeParameter_left_comaximal_denominator B D p q
    (by simpa only [D,freeParameterExtension_C] using hpq)
  obtain ⟨s,t,hst⟩ := freePolynomial_coprime_specialization A B C₁ D hpoly 0 1
    (by simp [A,C₁]) (Or.inl (by simpa [B] using hc)) P (-Q) f hf
    (by
      change P*B-(-Q)*D=_
      calc
        _ = P*B-(-(Q*D)) := congrArg (fun R : Polynomial (NCPolynomial k)=>P*B-R) (neg_mul Q D)
        _ = P*B+Q*D := sub_neg_eq_add _ _
        _ = _ := hPQ)
  refine ⟨s+t*e,?_⟩
  simpa only [B,D,coeff_add,coeff_C_mul,coeff_X_zero,mul_zero,zero_add,coeff_C_zero,
    add_mul,mul_assoc] using hst

end PolynomialWigner.FreeField
