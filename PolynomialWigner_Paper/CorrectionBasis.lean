import PolynomialWigner_Paper.CompressedTranspose
import PolynomialWigner_Paper.Reduction
import PolynomialWigner.SpectralReindexing

noncomputable section
open Matrix Filter Topology
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ)
set_option maxHeartbeats 1800000
open Pencil.PolynomialSchurRealization

structure CorrectionBasis (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (β : Beta) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ=X i)
    (U : Matrix (Fin N) (Fin N) ℂ) : Prop where
  left : Uᴴ*U=1
  right : U*Uᴴ=1
  spectral : evalMatrix p X = diagU U (eigen hp X hX)
  real : β = .one → ∀ i j, star (U i j)=U i j
  symm : β = .one → ∀ r, RealCoupling (P.K r) (S.schurLift X*U)

variable {β : Beta} (hp : SelfAdjointPolynomial p) (hX : ∀ i, (X i)ᴴ=X i)

theorem correctionBasis (hr : β = .one → RealCoefficients p)
    (hR : β = .one → ∀ r i j, star (X r i j)=X r i j) :
    ∃ U, CorrectionBasis S hp β X hX U := by
  let H : (evalMatrix p X).IsHermitian := hp N X hX
  by_cases h : β = .one
  · obtain ⟨U,hu,hv,hu',he⟩ := exists_real_eigenbasis_same_eigenvalues _ H
      ((hr h).evalMatrix_real X (hR h))
    exact ⟨U,hu,hv,he,fun _ => hu',fun _ => realCoupling S X hp (hr h) hX (hR h) U hu'⟩
  exact ⟨H.eigenvectorUnitary,unitary.coe_star_mul_self _,unitary.coe_mul_star_self _,
    H.spectral_theorem,fun hh => (h hh).elim,fun hh => (h hh).elim⟩

theorem basisWindow {U : Matrix (Fin N) (Fin N) ℂ} (hu : CorrectionBasis S hp β X hX U)
    (hn : 0 < N) (E : ℝ) (b : BoundaryData (Fintype.card κ)) :
    win (eigen hp X hX) E b (S.schurLift X*U) =
      win (eigen hp X hX) E b (S.overlapEigenvectors hp X hX) := by
  let H : (evalMatrix p X).IsHermitian := hp N X hX
  let V := (H.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hv : Vᴴ*V=1 := unitary.coe_star_mul_self _
  unfold win Pencil.PolynomialSchurRealization.overlapEigenvectors
  rw [windowError_eq_sum _ _ _ _ _ (S.schurLift_overlap_first_block X U hu.left),
      windowError_eq_sum _ _ _ _ _ (S.schurLift_overlap_first_block X V hv)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact basisIndependent (evalMatrix p X) _ _ _ _ (starPos hn) _ _ U V hu.left hu.right hv
    (unitary.coe_mul_star_self _) hu.spectral H.spectral_theorem

#print axioms correctionBasis
#print axioms basisWindow
end PolynomialWigner.Paper45
