import PolynomialWigner.FreeCentralizerGenerator

/-! Noncompositeness turns a polynomial centralizer generator into the
original polynomial itself. The scalar affine inverse is constructed. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

theorem noncomposite_composition_has_polynomial_inverse
    (p q : NCPolynomial k) (hp : Nonconstant p) (hnc : Noncomposite p)
    (F : Polynomial ℂ) (hF : p=Polynomial.aeval q F) :
    ∃ G : Polynomial ℂ,q=Polynomial.aeval p G := by
  have hd : F.natDegree ≤ 1 := by
    by_contra h
    exact hnc ⟨q,F,by omega,hF⟩
  have hf := Polynomial.eq_X_add_C_of_natDegree_le_one hd
  have he : p=algebraMap ℂ (NCPolynomial k) (F.coeff 1)*q+
      algebraMap ℂ (NCPolynomial k) (F.coeff 0) := by
    calc
      p=Polynomial.aeval q F := hF
      _=Polynomial.aeval q (Polynomial.C (F.coeff 1)*Polynomial.X+Polynomial.C (F.coeff 0)) :=
        congrArg (Polynomial.aeval q) hf
      _=_ := by rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C]
  have ha : F.coeff 1 ≠ 0 := by
    intro hz
    apply hp (F.coeff 0)
    simpa only [hz,map_zero,zero_mul,zero_add] using he
  refine ⟨Polynomial.C (F.coeff 1)⁻¹*(Polynomial.X-Polynomial.C (F.coeff 0)),?_⟩
  rw [map_mul,map_sub,Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C,he]
  simp only [add_sub_cancel_right,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]

theorem noncomposite_centralizer_of_generator
    (p q : NCPolynomial k) (hp : Nonconstant p) (hnc : Noncomposite p)
    (hgen : ∀r : NCPolynomial k,p*r=r*p → ∃a : Polynomial ℂ,r=Polynomial.aeval q a) :
    ∀r : NCPolynomial k,p*r=r*p → ∃a : Polynomial ℂ,r=Polynomial.aeval p a := by
  obtain ⟨F,hF⟩ := hgen p rfl
  obtain ⟨G,hG⟩ := noncomposite_composition_has_polynomial_inverse p q hp hnc F hF
  intro r hr
  obtain ⟨a,ha⟩ := hgen r hr
  refine ⟨a.comp G,?_⟩
  rw [Polynomial.aeval_comp,←hG]
  exact ha

theorem noncomposite_centralizer_of_integrallyClosed
    (p : NCPolynomial k) (hp : Nonconstant p) (hnc : Noncomposite p)
    (hclosed : @IsIntegrallyClosed (freeCentralizer p) (centralizerCommRing p hp)) :
    ∀r : NCPolynomial k,p*r=r*p → ∃a : Polynomial ℂ,r=Polynomial.aeval p a := by
  obtain ⟨q,_,_,hgen⟩ := centralizer_polynomial_generator_of_integrallyClosed p hp hclosed
  exact noncomposite_centralizer_of_generator p q hp hnc hgen

end PolynomialWigner
