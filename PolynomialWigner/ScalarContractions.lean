import PolynomialWigner.ScalarDysonIdentity

/-! The actual finite-size scalar contractions in (4.22)–(4.24). -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

def internalTraceMatrix (r : Fin k)
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) : Matrix (Fin N) (Fin N) ℂ :=
  physicalTraceMatrix (Matrix.traceLinearMap (Fin (d+1)) ℂ ℂ) (P.K r) G

/-- The transpose acts on the physical block indices only. -/
def scalarTransposeContraction
    (G : Matrix (Fin N) (Fin N) (InternalMatrix d)) : ℂ :=
  (N:ℂ)⁻¹ * ∑ r, physicalScalarTrace (N:ℂ)⁻¹
    (physicalLift (P.K r) * G.transpose * physicalLift (P.K r) * G)

def scalarInteraction (β : Beta) (σ : ℂ)
    (G H : Matrix (Fin N) (Fin N) (InternalMatrix d)) : ℂ :=
  (2/(β.value*(N:ℂ)^3*σ)) * ∑ r, Matrix.trace
    (P.internalTraceMatrix r G *
      P.internalTraceMatrix r (H*physicalLift (distinguished d)*H))

end Pencil
end PolynomialWigner
