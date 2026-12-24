import PolynomialWigner_Paper.Affine

/-! Lemma 2.10. The spectral description uses diagonal matrices, so every
choice of orthonormal eigenbasis is allowed, even at repeated eigenvalues. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
  (S : P.PolynomialSchurRealization p)
set_option maxHeartbeats 1800000

def SchurIdentities (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (C : ℝ) : Prop :=
  let G := (P.evaluate z X)⁻¹
  let g := (evalMatrix p X - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹
  let D := S.schurBackground X
  let V := S.schurLift X
  let J := fullPhysicalLift (n:=Fin N) (distinguished (Fintype.card κ))
  G = D + V*g*Vᴴ ∧ Dᴴ=D ∧ D*J=0 ∧ J*D=0 ∧ Vᴴ*J*V=1 ∧
  (∀ i j, G (0,i) (0,j) = g i j) ∧
  physicalBlockMean (N:ℂ)⁻¹ (physicalBlocks G) 0 0 = (N:ℂ)⁻¹ * trace g ∧
  AffineIdentities P X z ∧ hermitianImag G = V*hermitianImag g*Vᴴ ∧
  (∀ (a : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℂ), Uᴴ*U=1 → U*Uᴴ=1 →
    evalMatrix p X = U * diagonal (fun i => (a i:ℂ)) * Uᴴ →
    let W := V*U
    G=D+W*diagonal (fun i => ((a i:ℂ)-z)⁻¹)*Wᴴ ∧
    G*J*G=W*diagonal (fun i => (((a i:ℂ)-z)⁻¹)^2)*Wᴴ ∧ Wᴴ*J*W=1) ∧
  ‖D‖ + ‖V‖ ≤ C ∧ WardOrder G (hermitianImag G) z.im C ∧
  WardOrder Gᴴ (hermitianImag G) z.im C

theorem coefficientBounds (C₀ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) [NeZero N] (X : Fin k → Matrix (Fin N) (Fin N) ℂ),
      (∀ r, ‖X r‖ ≤ C₀) → ‖S.schurBackground X‖ + ‖S.schurLift X‖ ≤ B := by
  let R := max 1 C₀
  have hr : 1 ≤ R := le_max_left _ _
  have hD := polynomialBlockL2Constant_nonneg S.backgroundPolynomial R
  have hV := polynomialBlockL2Constant_nonneg S.liftPolynomial R
  refine ⟨1 + (polynomialBlockL2Constant S.backgroundPolynomial R +
    polynomialBlockL2Constant S.liftPolynomial R), by positivity, ?_⟩
  intro N _ X hX
  have hx : ∀ r, ‖X r‖ ≤ R := fun r => (hX r).trans (le_max_right _ _)
  exact (add_le_add (l2OpNorm_le_of_action _ _ hD
    (l2ActionBound_evalPolynomialMatrix S.backgroundPolynomial X R hr hx))
    (l2OpNorm_le_of_action _ _ hV (S.schurLift_l2_bound X R hr hx))).trans
    (le_add_of_nonneg_left zero_le_one)

theorem schurIdentities (hp : SelfAdjointPolynomial p) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (X : Fin k → Matrix (Fin N) (Fin N) ℂ),
      (∀ r, (X r)ᴴ=X r) → (∀ r, ‖X r‖ ≤ C₀) →
      ∀ z : ℂ, z.im ≠ 0 → SchurIdentities S X z C := by
  obtain ⟨B,hB,hh⟩ := coefficientBounds S C₀
  refine ⟨B + 2*B^2, by positivity, ?_⟩
  intro N _ X hX hn z hz
  have h := hh N X hn
  have hd := S.schurBackground_hermitian X hX
  have hv := S.schurLift_distinguished_gram X
  have hdj := S.schurBackground_mul_distinguished X
  have hjd := S.distinguished_mul_schurBackground X
  have he := S.schur_decomposition hp X hX z hz
  have hf := (S.realizes hp N X z hX hz).2
  have ha := affineIdentities P X hX (fun w hw => (S.realizes hp N X w hX hw).1) z hz
  have da : 2 * ‖S.schurBackground X‖^2 ≤ B + 2*B^2 := by
    have hu := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have va : 2 * ‖S.schurLift X‖^2 ≤ B + 2*B^2 := by
    have hu := (le_add_of_nonneg_left (norm_nonneg _)).trans h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu 2]
  refine ⟨he,hd,hdj,hjd,hv,hf,?_,ha,?_,?_,h.trans (le_add_of_nonneg_right (by positivity)),?_,?_⟩
  · simp only [physicalBlockMean,trace,Matrix.smul_apply,Matrix.sum_apply,diag_apply,
      physicalBlocks_apply,hf,smul_eq_mul]
  · rw [he]
    unfold hermitianImag
    simp only [conjTranspose_add,hd,conjTranspose_mul,conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,add_sub_add_left_eq_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul]
  · intro a U hu hu' hH
    exact ⟨S.spectral_inverse_in_basis hp X hX a U hu hu' hH z hz,
      S.spectral_projected_square_in_basis hp X hX a U hu hu' hH z hz,
      S.schurLift_basis_distinguished_gram X U hu⟩
  · exact wardOrderOfFactor _ _ _ _ _ _ hz (he.trans (by rw [Matrix.mul_assoc]))
      hjd hv hd hdj ha.2.1 da va
  · refine wardOrderOfFactor _ _ _ _ _ ((evalMatrix p X - z • 1)⁻¹ᴴ * (S.schurLift X)ᴴ)
      hz ?_ hjd hv hd hdj ?_ da va
    · rw [he,conjTranspose_add,hd,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    · rw [conjTranspose_conjTranspose]; exact ha.1

#print axioms schurIdentities
end PolynomialWigner.Paper45
