import PolynomialWigner.MinimalDeterministicAssembly

/-! The deterministic inputs used by the regular two-resolvent law. These
properties apply to any polynomial Schur linearization and impose no
minimality or irreducibility requirement. -/
noncomputable section
namespace PolynomialWigner
variable {k d : ℕ}

structure GenericDeterministicData (p : NCPolynomial k) (_hp : SelfAdjointPolynomial p)
    (P : Pencil k d) (D : DysonData P) where
  realizes : P.Realizes p
  holomorphic : UpperHolomorphic D
  uniform_inverse_growth : ∀ (z : ℕ → ℂ), (∀ N, (z N).im ≠ 0) →
    ∀ M : ℝ, 0 ≤ M → ∀ e : ℕ, (∀ N, 0 < N → |(z N).im|⁻¹ ≤ M * (N : ℝ)^e) →
      UniformEntryBound k (fun N => Fin (d+1) × Fin N) (fun N => Fin (d+1) × Fin N)
        (fun N x => (P.evaluate (z N) (hermitianMatricesFromEntries x))⁻¹)

def MinimalDeterministicData.toGeneric {p : NCPolynomial k} {hp : SelfAdjointPolynomial p}
    {P : Pencil k d} {D : DysonData P} (A : MinimalDeterministicData p hp P D) :
    GenericDeterministicData p hp P D :=
  ⟨A.realizes,A.holomorphic,A.uniform_inverse_growth⟩

end PolynomialWigner
