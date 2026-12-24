import PolynomialWigner.FreeCentralizerEmbedding

/-! The commutative ring structure on an actual nonconstant free-polynomial
centralizer, using the proved commutativity theorem and its existing ring
operations. No commutativity hypothesis is added. -/
noncomputable section
namespace PolynomialWigner
variable {k : ℕ}

def centralizerCommRing (p : NCPolynomial k) (hp : Nonconstant p) :
    CommRing (freeCentralizer p) :=
  { inferInstanceAs (Ring (freeCentralizer p)) with
    mul_comm := fun q r => Subtype.ext
      (freeCentralizer_commutative p q r hp
        ((mem_freeCentralizer p q).mp q.property)
        ((mem_freeCentralizer p r).mp r.property)) }

end PolynomialWigner
