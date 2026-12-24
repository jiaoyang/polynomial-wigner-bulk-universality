import PolynomialWigner.MinimalSchurL2

/-! The concrete Schur representation as an interface for the actual pencil. -/
noncomputable section
namespace PolynomialWigner

structure Pencil.SchurRepresentation {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) where
  H : Matrix (Fin N) (Fin N) ℂ
  D : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ
  V : Matrix (Fin (d+1) × Fin N) (Fin N) ℂ
  hermitian_H : H.IsHermitian
  hermitian_D : D.conjTranspose=D
  inverse_eq : ∀ z : ℂ, z.im≠0 → (P.evaluate z X)⁻¹=D+V*(H-z • 1)⁻¹*V.conjTranspose

namespace Pencil.SchurRepresentation
variable {k d N : ℕ} {P : Pencil k d} {X : Fin k → Matrix (Fin N) (Fin N) ℂ}

theorem inverse_eq_schur (S : P.SchurRepresentation X) (E η : ℝ) (hη : η≠0) :
    (P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) X)⁻¹=schurHermitianResolvent S.D S.V S.H E η :=
  S.inverse_eq _ (by simpa using hη)
end Pencil.SchurRepresentation

/-- Every actual minimal polynomial pencil has this representation. The
lift and background are the fixed polynomial matrices proved above. -/
def polynomialMinimalPencilSchurRepresentation {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀ r, polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀ w, polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ r,(X r).conjTranspose=X r) :
    (polynomialMinimalPencil p hp b₀ hb hr hs B).SchurRepresentation X where
  H := evalMatrix p X
  D := minimalSchurBackground p b₀ hb hr B X
  V := minimalSchurLift p b₀ hb hr B X
  hermitian_H := hp N X hX
  hermitian_D := minimalSchurBackground_hermitian p hp b₀ hN hb hr ho hs B X hX
  inverse_eq := polynomialMinimalPencil_schur_decomposition p hp b₀ hN hb hr ho hs B X hX

end PolynomialWigner
