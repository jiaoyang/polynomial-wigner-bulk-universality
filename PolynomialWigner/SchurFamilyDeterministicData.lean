import PolynomialWigner.GenericOrdinarySignedTraces
import PolynomialWigner.SchurFamilyInverseGrowth

/-! The generic deterministic regular-trace input is supplied by a literal
polynomial Schur family and its actual holomorphic branch. -/
noncomputable section
namespace PolynomialWigner
namespace Pencil.PolynomialSchurFamily
variable {k d : ℕ} {P : Pencil k d} (F : P.PolynomialSchurFamily)

def genericDeterministicData {p : NCPolynomial k} (hp : SelfAdjointPolynomial p)
    (hP : P.Realizes p) (D : DysonData P) (hHol : UpperHolomorphic D) :
    GenericDeterministicData p hp P D where
  realizes := hP
  holomorphic := hHol
  uniform_inverse_growth := F.uniform_inverse_growth

end Pencil.PolynomialSchurFamily
end PolynomialWigner
