import PolynomialWigner.ProjectedStability

/-!
# The exact projected Dyson identity

This is the deterministic rearrangement in (3.37)--(3.40).  The raw defect is
kept as an actual expression.  Cumulant expansion and stochastic estimates
are not built into the algebraic identity as assumptions.
-/

noncomputable section
namespace PolynomialWigner
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix defect before subtracting the boundary Dyson equation. -/
def twoResolventDefect (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (K J Gs Gt Y Ba E₂ : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (K - z • J) * Y - Ba * Gt - S Gs * Y - S Y * Gt - E₂

/-- The explicit second-cumulant error (3.40), before projection. -/
def projectedDysonError (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (J Ms Mt Gs Gt Y E₂ : Matrix n n ℂ) (z E : ℂ) : Matrix n n ℂ :=
  S (Gs - Ms) * Y + S Y * (Gt - Mt) + (z - E) • (J * Y) + E₂

/-- The leading stability operator and all four error terms, with the order
of every matrix preserved. -/
theorem two_resolvent_dyson_rearrangement
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (K J Ms Mt Gs Gt Y Ba E₂ : Matrix n n ℂ) (z E : ℂ)
    (hDyson : Ms * (K - E • J - S Ms) = 1) :
    stabilityLinear S Ms Mt Y = Ms * Ba * Gt +
      Ms * projectedDysonError S J Ms Mt Gs Gt Y E₂ z E +
      Ms * twoResolventDefect S K J Gs Gt Y Ba E₂ z := by
  have h := congrArg (fun T => T * Y) hDyson
  simp only [one_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc] at h
  change Y - Ms * S Y * Mt = _
  calc
    Y - Ms * S Y * Mt =
        (Ms * K * Y - E • (Ms * J * Y) - Ms * S Ms * Y) - Ms * S Y * Mt :=
      congrArg (fun T => T - Ms * S Y * Mt) h.symm
    _ = _ := by
      unfold projectedDysonError twoResolventDefect
      simp only [map_sub, sub_smul, sub_mul, mul_sub, mul_add, add_mul,
        mul_smul_comm, smul_mul_assoc]
      noncomm_ring

/-- The projected identity underlying (3.34).  The last term is exactly the
defect whose expectation is expanded by the entry-block cumulant formula. -/
theorem projected_dyson_identity
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (K J Ms Mt Gs Gt Y Ba Bb D E₂ : Matrix n n ℂ) (z E : ℂ)
    (hDyson : Ms * (K - E • J - S Ms) = 1)
    (hD : D - S (Mt * D * Ms) = Bb) :
    Matrix.trace (Bb * Y) = Matrix.trace (D * Ms * Ba * Gt) +
      Matrix.trace (D * Ms * projectedDysonError S J Ms Mt Gs Gt Y E₂ z E) +
      Matrix.trace (D * Ms * twoResolventDefect S K J Gs Gt Y Ba E₂ z) := by
  have ha := stability_trace_adjoint S hS Ms Mt Y D
  change Matrix.trace (stabilityLinear S Ms Mt Y * D) =
    Matrix.trace (Y * (D - S (Mt * D * Ms))) at ha
  rw [hD, Matrix.trace_mul_comm Y Bb] at ha
  rw [← ha, Matrix.trace_mul_comm _ D,
    two_resolvent_dyson_rearrangement S K J Ms Mt Gs Gt Y Ba E₂ z E hDyson]
  simp only [mul_add, Matrix.trace_add, mul_assoc]

/-- Multiplying by a scalar test function preserves the exact projected
identity; this is the pointwise identity subsequently integrated. -/
theorem projected_dyson_identity_test
    (S : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hS : ∀ R T, Matrix.trace (S R * T) = Matrix.trace (R * S T))
    (K J Ms Mt Gs Gt Y Ba Bb D E₂ : Matrix n n ℂ) (z E F : ℂ)
    (hDyson : Ms * (K - E • J - S Ms) = 1)
    (hD : D - S (Mt * D * Ms) = Bb) :
    Matrix.trace (Bb * Y) * F =
      (Matrix.trace (D * Ms * Ba * Gt) +
        Matrix.trace (D * Ms * projectedDysonError S J Ms Mt Gs Gt Y E₂ z E)) * F +
      Matrix.trace (D * Ms * twoResolventDefect S K J Gs Gt Y Ba E₂ z) * F := by
  rw [projected_dyson_identity S hS K J Ms Mt Gs Gt Y Ba Bb D E₂ z E hDyson hD,
    add_mul]

end PolynomialWigner
