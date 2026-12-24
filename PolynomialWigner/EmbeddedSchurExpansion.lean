import PolynomialWigner.EmbeddedMinorResolvent
import PolynomialWigner.FluctuationResolventWords

/-! Actual inverse-diagonal replacement in every embedded minor. These are
the noncommutative identities evaluated by the fluctuation-word expansion. -/
noncomputable section
namespace PolynomialWigner
variable {k d M N : ℕ}

theorem Pencil.actualSchurComplement_mul_diagonal (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (M+1)) :
    P.actualSchurComplement z X i * P.physicalResolvent z X i i = 1 :=
  P.actual_minor_schur_equation hP z hz X hX i

theorem Pencil.diagonal_mul_actualSchurComplement (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (M+1)) :
    P.physicalResolvent z X i i * P.actualSchurComplement z X i = 1 :=
  Matrix.mul_eq_one_comm.mp (P.actualSchurComplement_mul_diagonal hP z hz X hX i)

theorem Pencil.actualSchurComplement_eq_diagonal_inv (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin (M+1)) (Fin (M+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (i : Fin (M+1)) :
    P.actualSchurComplement z X i = (P.physicalResolvent z X i i)⁻¹ :=
  (Matrix.inv_eq_left_inv (P.actualSchurComplement_mul_diagonal hP z hz X hX i)).symm

/-- Deleting another surviving row expands the actual inverse diagonal
block with exactly two off-diagonal resolvent factors. -/
theorem Pencil.embedded_schur_expansion (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im ≠ 0)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (e : Fin (M+2) ↪ Fin N) (a : Fin (M+2)) (i : Fin (M+1)) :
    P.actualSchurComplement z (embeddedInput X e) (a.succAbove i) =
      P.actualSchurComplement z (embeddedInput X (eraseEmbeddedIndex e a)) i -
      P.actualSchurComplement z (embeddedInput X e) (a.succAbove i) *
        P.embeddedResolvent z X e (a.succAbove i) a *
        P.actualSchurComplement z (embeddedInput X e) a *
        P.embeddedResolvent z X e a (a.succAbove i) *
        P.actualSchurComplement z (embeddedInput X (eraseEmbeddedIndex e a)) i := by
  apply FluctuationWord.inverse_replacement
  · exact P.actualSchurComplement_mul_diagonal hP z hz _
      (embeddedInput_hermitian X e hX) _
  · exact P.diagonal_mul_actualSchurComplement hP z hz _
      (embeddedInput_hermitian X (eraseEmbeddedIndex e a) hX) _
  · exact P.embedded_resolvent_expansion hP z hz X hX e a i i

end PolynomialWigner
