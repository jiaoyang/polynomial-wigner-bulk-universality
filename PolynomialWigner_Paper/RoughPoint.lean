import PolynomialWigner_Paper.ActualTests
import PolynomialWigner.SchurFamilyInverseGrowth

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d k N : ℕ}
set_option maxHeartbeats 1150000

def inflated (d : ℕ) (b : ℝ) := 1 + blockConstant d*b + b + b^2

theorem inflatedPoint (G : Full d N) {b : ℝ} (hb : 0 ≤ b) (h : L2ActionBound G b) :
    Point G 1 (inflated d b) := by
  have he := mul_nonneg (blockConstant_nonneg (d:=d)) hb
  have h1 : 1 ≤ inflated d b := by unfold inflated; linarith only [he,hb,sq_nonneg b]
  have h2 : b^2 ≤ inflated d b / 1 := by unfold inflated; linarith only [he,hb]
  refine ⟨zero_lt_one,le_rfl,h1,?_,?_,fun i => (rowEnergy_le_action G b (h.conjTranspose hb) i).trans h2,
    fun i => (rowEnergy_le_action Gᴴ b (by rw [conjTranspose_conjTranspose]; exact h) i).trans h2⟩
  · intro i j
    apply (opNorm_le _).trans
    have he' : ∀ a c, ‖physicalBlocks G i j a c‖ ≤ b := fun a c => h.entry_norm_le hb (a,i) (c,j)
    apply (mul_le_mul_of_nonneg_left (maxEntry_le_of_bound _ b hb he') blockConstant_nonneg).trans
    unfold inflated
    linarith only [he,hb,sq_nonneg b]
  · apply (l2OpNorm_le_of_action _ _ hb h).trans
    unfold inflated
    linarith only [he,hb,sq_nonneg b]

theorem growthId : CutoffPolynomialBound (fun x => x) :=
  ⟨1,zero_le_one,1,fun x hx => by simp [abs_of_nonneg (zero_le_one.trans hx)]⟩

open CutoffPolynomialBound in
theorem roughPoint {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p) :
    ∃ C : ℝ → ℝ, CutoffPolynomialBound C ∧
    ∀ N, 0 < N → ∀ x : Config k N, ∀ z : ℂ, 1 ≤ (N:ℝ)*|z.im| → |z.im| ≤ 1 →
      Point (P.evaluate z (hermitianMatricesFromEntries x))⁻¹ 1 (C (scaledEntryEnvelope N x)) := by
  let D := polynomialBlockL2Constant S.backgroundPolynomial
  let V := polynomialBlockL2Constant S.liftPolynomial
  let b := fun R => 2*(D R+(V R)^2)*R
  have hd := polynomialBlockL2Constant_cutoffPolynomialBound S.backgroundPolynomial
  have hv := polynomialBlockL2Constant_cutoffPolynomialBound S.liftPolynomial
  have hb : CutoffPolynomialBound b := ((const 2).mul (hd.add (hv.pow 2))).mul growthId
  refine ⟨fun R => inflated (Fintype.card κ) (b R),(((const 1).add ((const _).mul hb)).add hb).add (hb.pow 2),?_⟩
  intro N hn x z hη hs
  letI : NeZero N := ⟨hn.ne'⟩
  let X := hermitianMatricesFromEntries x
  let R := scaledEntryEnvelope N x
  have hr : 1 ≤ R := scaledEntryEnvelope_one_le hn x
  have hx : ∀ r, ‖X r‖ ≤ R := by
    intro r
    apply l2OpNorm_le_of_action _ _ (zero_le_one.trans hr)
    have hh := embeddedInput_l2ActionBound_entryEnvelope x (Function.Embedding.refl (Fin N)) r
    simpa only [embeddedInput,Function.Embedding.refl_apply,Matrix.submatrix_id_id,X,R] using hh
  have hd' : 0 ≤ D R := polynomialBlockL2Constant_nonneg _ _
  have hv' : 0 ≤ V R := polynomialBlockL2Constant_nonneg _ _
  have hb' : 0 ≤ b R := by unfold b; positivity
  apply inflatedPoint _ hb'
  have hX := hermitianMatricesFromEntries_hermitian x
  have he := pos_of_mul_pos_right (zero_lt_one.trans_le hη) (Nat.cast_nonneg N)
  have hD : L2ActionBound (S.schurBackground X) (D R) :=
    l2ActionBound_evalPolynomialMatrix S.backgroundPolynomial X R hr hx
  have hV : L2ActionBound (S.schurLift X) (V R) := S.schurLift_l2_bound X R hr hx
  have ht := l2ActionBound_schur_resolvent _ _ _ (hp N X hX) z.re z.im he hs
    _ _ hd' hv' hD hV (hV.conjTranspose hv')
  unfold schurHermitianResolvent at ht
  rw [Complex.re_add_im,← S.schur_decomposition hp X hX z (abs_pos.mp he)] at ht
  apply ht.mono (by positivity)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (((inv_le_iff_one_le_mul₀ he).mpr hη).trans (natCast_le_scaledEntryEnvelope x)) (by positivity)

#print axioms roughPoint
end PolynomialWigner.Paper45
