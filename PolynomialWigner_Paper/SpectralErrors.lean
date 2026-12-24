import PolynomialWigner_Paper.SpectralForms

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

def SpectralErrors (P : Pencil k d) (β : Beta) (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (V : Lifted d N) (x : Fin N → ℝ) (σ B : ℝ) : Prop :=
  ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 →
    (β = .one → ‖transTerm P X z - spectralForm P V true (pole x z) (pole x z)‖ ≤
      transCost P B * ((N:ℝ)⁻¹ + (N:ℝ)⁻¹^2 * ∑ i, 1/‖(x i:ℂ)-z‖)) ∧
    ‖pairTerm P X σ z w - spectralForm P V false (pole x z) (secondPole x w σ)‖ ≤
      pairBgCost P B σ * ((N:ℝ)⁻¹^3 * ∑ i, 1/‖(x i:ℂ)-w‖^2)

theorem spectralErrors (hu : CorrectionBasis S hp β X hX U)
    (hs : 0 < σ) (hb : 0 < B) (hc : ‖S.schurBackground X‖ + ‖S.schurLift X‖ ≤ B) :
    SpectralErrors P β X (S.schurLift X*U) (eigen hp X hX) σ B := by
  intro z w hz hw
  let x := eigen hp X hX
  let V := S.schurLift X*U
  let D := S.schurBackground X
  have hd : L2ActionBound D B :=
    action_of_norm ((le_add_of_nonneg_right (norm_nonneg _)).trans hc)
  have hv : L2ActionBound V B := by
    have h : L2ActionBound (S.schurLift X) B :=
      action_of_norm ((le_add_of_nonneg_left (norm_nonneg _)).trans hc)
    simpa only [mul_one] using h.mul (l2ActionBound_unitary _ hu.left)
  have he (z : ℂ) (hz : z.im ≠ 0) :
      P.physicalResolvent z X = physicalBlocks (D+V*diagonal (invGap x z)*Vᴴ) :=
    congrArg physicalBlocks (S.spectral_inverse_in_basis hp X hX x U hu.left hu.right hu.spectral z hz)
  constructor
  · intro hβ
    rw [transTerm,he z hz,transExpand]
    apply (compressedTransposeError P D V (invGap x z) (hu.symm hβ) B B
      (fun r => ‖P.K r‖) hb.le hb.le (fun _ => norm_nonneg _) hd
      (fun _ => l2ActionBound_opNorm _) hv).trans
    simp only [invGap,norm_inv,one_div]
    let A := ((Fintype.card κ+1:ℕ):ℝ)*partialTransposeBound (Fin (Fintype.card κ+1)) B*B*
      (∑ r, ‖P.K r‖^2)
    let C := 2*partialTransposeBound (Fin (Fintype.card κ+1)) B*B^2*(∑ r, ‖P.K r‖^2)
    let L := ∑ i, ‖(x i:ℂ)-z‖⁻¹
    change (N:ℝ)⁻¹^2*(A*N+C*L) ≤ (A+C)*((N:ℝ)⁻¹+(N:ℝ)⁻¹^2*L)
    have ht : 0 ≤ partialTransposeBound (Fin (Fintype.card κ+1)) B := Real.sqrt_nonneg _
    have ha : 0 ≤ A := by unfold A; positivity
    have hcc : 0 ≤ C := by unfold C; positivity
    have hl : 0 ≤ L := by unfold L; positivity
    have hn : (N:ℝ)⁻¹^2*N=(N:ℝ)⁻¹ := by by_cases h : (N:ℝ)=0 <;> simp [h,sq,mul_assoc]
    linarith only [congrArg (A * ·) hn,
      show 0 ≤ A*(N:ℝ)⁻¹^2*L by positivity,show 0 ≤ C*(N:ℝ)⁻¹ by positivity]
  · rw [pairTerm,he z hz,he w hw,pairExpand]
    apply (P.scalarInteraction_spectral_error .two (σ:ℂ) D V (invGap x z) (invGap x w)
      (S.schurBackground_mul_distinguished X) (S.distinguished_mul_schurBackground X)
      (S.schurLift_basis_distinguished_gram X U hu.left) B B (fun r => ‖P.K r‖) hb.le hb.le
      (fun _ => norm_nonneg _) hd (fun _ => l2ActionBound_opNorm _) hv).trans
    rw [pairScale N hs]
    simp only [invGap,norm_inv,one_div,inv_pow,pairBgCost,x]
    exact le_of_eq (by ring)

#print axioms spectralErrors
end PolynomialWigner.Paper45
