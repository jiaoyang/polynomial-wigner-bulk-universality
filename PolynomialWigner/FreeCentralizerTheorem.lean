import PolynomialWigner.FreeCentralizerIntegralClosure
import PolynomialWigner.NoncompositeCentralizer

/-! Bergman's centralizer theorem for the complex free polynomial algebra,
assembled from the proved embedding, integral closedness and polynomial
Lüroth theorem. All structural conclusions are unconditional. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

/-- Every centralizer of a nonconstant free polynomial is a polynomial
algebra in one actual nonconstant free polynomial. -/
theorem centralizer_polynomial_generator (p : NCPolynomial k) (hp : Nonconstant p) :
    ∃q : NCPolynomial k,Nonconstant q ∧ p*q=q*p ∧
      ∀r : NCPolynomial k,p*r=r*p → ∃a : Polynomial ℂ,r=Polynomial.aeval q a :=
  centralizer_polynomial_generator_of_integrallyClosed p hp (centralizer_isIntegrallyClosed p hp)

/-- A noncomposite free polynomial generates its own centralizer. -/
theorem noncomposite_centralizer (p : NCPolynomial k) (hp : Nonconstant p)
    (hnc : Noncomposite p) :
    ∀r : NCPolynomial k,p*r=r*p → ∃a : Polynomial ℂ,r=Polynomial.aeval p a :=
  noncomposite_centralizer_of_integrallyClosed p hp hnc (centralizer_isIntegrallyClosed p hp)

end PolynomialWigner
