import PolynomialWigner_Paper.Corrections
import PolynomialWigner.CorrectedScalarMean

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

theorem symmetricCompression (K : InternalMatrix d) (V : Lifted d N)
    (hK : Kᴴ=K) (hv : RealCoupling K V) (f : Fin N → ℂ) :
    (fullInternalTrace K (V*diagonal f*Vᴴ))ᵀ = fullInternalTrace K (V*diagonal f*Vᴴ) := by
  have he (l i j : Fin N) :
      fullInternalTrace K (liftedColumnProjector V l) i j = coupling K V j i l l := by
    change trace (K * physicalBlocks (liftedColumnProjector V l) i j) = _
    simp only [trace,diag_apply,Matrix.mul_apply,physicalBlocks_apply,liftedColumnProjector,
      Matrix.of_apply,coupling]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hk (u v) : star (K u v) = K v u := congrArg (fun M => M v u) hK
  rw [spectral_sandwich_eq_projectors]
  ext i j
  simp only [map_sum,map_smul,transpose_apply,Matrix.sum_apply,Matrix.smul_apply,he]
  apply Finset.sum_congr rfl
  intro l _
  rw [← hv i j l l]
  congr 1
  simp only [coupling,star_sum,StarMul.star_mul,star_star,hk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

include S hp hX in
theorem projectedSymmetry (hr : RealCoefficients p)
    (hR : ∀ i a b, star (X i a b)=X i a b) (hz : z.im ≠ 0) (r : Fin k) :
    let G := P.physicalResolvent z X
    let T := P.internalTraceMatrix r (G*physicalLift (distinguished (Fintype.card κ))*G)
    Tᵀ=T := by
  obtain ⟨U,hu⟩ := correctionBasis S X hp hX (β:=.one) (fun _ => hr) (fun _ => hR)
  let G := (P.evaluate z X)⁻¹
  have he : (fullInternalTrace (P.K r) (G*fullPhysicalLift (distinguished (Fintype.card κ))*G))ᵀ =
      fullInternalTrace (P.K r) (G*fullPhysicalLift (distinguished (Fintype.card κ))*G) := by
    unfold G
    have h := S.spectral_projected_square_in_basis hp X hX _ U hu.left hu.right hu.spectral z hz
    dsimp only at h
    rw [h]
    exact symmetricCompression _ _ (P.hermitian r) (hu.symm rfl r) _
  simpa only [G,fullInternalTrace_apply,map_mul,fullPhysicalLift,AlgEquiv.apply_symm_apply,
    Pencil.physicalResolvent,Pencil.internalTraceMatrix] using he

#print axioms projectedSymmetry
end PolynomialWigner.Paper45
