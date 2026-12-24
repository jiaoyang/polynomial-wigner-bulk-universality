import PolynomialWigner_Paper.BackgroundRate

noncomputable section
open Matrix Filter Topology
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p)
    (X Y : Fin k → Matrix (Fin N) (Fin N) ℂ)
set_option maxHeartbeats 1800000
open Pencil.PolynomialSchurRealization
open scoped Matrix.L2OpNorm
variable {β : Beta} (hp : SelfAdjointPolynomial p) (hX : ∀ i, (X i)ᴴ=X i)
    {U : Matrix (Fin N) (Fin N) ℂ} {B σ : ℝ} {z w : ℂ}

/-- Lemma 6.8. One choice of eigenbasis works simultaneously at all
nonreal energies. The coefficient bound alone suffices for the first pair
of inequalities. The microscopic event improves both remainders. -/
theorem spectralCorrections (hr : β = .one → RealCoefficients p) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N] (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ i, (X i)ᴴ=X i), (β = .one → ∀ i a b, star (X i a b) = X i a b) →
    (∀ i, ‖X i‖ ≤ R) → ∃ U, CorrectionBasis S hp β X hX U ∧
    let V := S.schurLift X*U
    let x := eigen hp X hX
    (∀ σ : ℝ, 0 < σ → SpectralErrors P β X V x σ B) ∧
    ∀ (E : ℝ) (b : BoundaryData (Fintype.card κ)) (T : Set ℂ) (ξ C M L : ℝ),
      0 < ξ → 1 ≤ C → 0 < M → Micro hp P E b T ξ R C M L X hX →
      Background P β X V x E b T ξ (bgCost P b B C M ξ) := by
  obtain ⟨B,hb,h⟩ := coefficientBounds S R
  refine ⟨B,hb,?_⟩
  intro N _ X hX hR hC
  obtain ⟨U,hu⟩ := correctionBasis S X hp hX hr hR
  have he := fun (σ : ℝ) (hs : 0 < σ) => spectralErrors S X hp hX hu hs hb (h N X hC)
  refine ⟨U,hu,he,?_⟩
  intro E b T ξ C M L hx hc hm a
  exact a.background hc hm hx hb (he _ (sigmaPos b))

#print axioms spectralCorrections
end PolynomialWigner.Paper45
