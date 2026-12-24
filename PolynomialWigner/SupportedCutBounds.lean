import PolynomialWigner.GlobalJetMeasurability
import PolynomialWigner.HigherCumulants

/-!
# Cut bounds retaining exactly one regular block

The homogeneous grading strengthens the maximum regular-degree bound: every
monomial of every mixed derivative contains exactly one long regular block.
Consequently estimates are linear in its local two-site norm, even when that
norm is smaller than one. This is essential for Hilbert--Schmidt square sums.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
namespace SupportedResolventWord

/-- Exact regular degree of every monomial, as opposed to the maximum degree. -/
inductive Homogeneous : SupportedResolventWord → ℕ → Prop
  | zero (r : ℕ) : Homogeneous .zero r
  | single (b : Bool) : Homogeneous (.single b) 0
  | regular : Homogeneous .regular 1
  | add {e f : SupportedResolventWord} {r : ℕ}
      (he : Homogeneous e r) (hf : Homogeneous f r) : Homogeneous (.add e f) r
  | join (b : Bool) {e f : SupportedResolventWord} {r s : ℕ}
      (he : Homogeneous e r) (hf : Homogeneous f s) : Homogeneous (.join b e f) (r+s)

namespace Homogeneous

theorem differentiate {e : SupportedResolventWord} {r : ℕ} (h : Homogeneous e r) (b : Bool) :
    Homogeneous (SupportedResolventWord.differentiate b e) r := by
  induction h with
  | zero r => exact .zero r
  | single c => exact .join b (.single c) (.single c)
  | regular => exact .add (.join b (.single false) .regular) (.join b .regular (.single true))
  | add he hf ihe ihf => exact .add ihe ihf
  | join c he hf ihe ihf => exact .add (.join c ihe hf) (.join c he ihf)

theorem iterate {e : SupportedResolventWord} {r : ℕ} (h : Homogeneous e r) (b : Bool) (m : ℕ) :
    Homogeneous ((SupportedResolventWord.differentiate b)^[m] e) r := by
  induction m with
  | zero => exact h
  | succ m ih => simpa only [Function.iterate_succ_apply'] using ih.differentiate b

end Homogeneous

theorem mixedRegular_homogeneous (q : ℕ × ℕ) : Homogeneous (mixedRegular q) 1 :=
  (Homogeneous.regular.iterate true q.2).iterate false q.1

/-- Multiplication at a supported direction only uses entries of its two
factors with both endpoints in that fixed support. -/
theorem norm_supported_sandwich_restricted {n A : Type*} [Fintype n] [NormedRing A]
    (V U W : Matrix n n A) (S : Finset n)
    (hU : ∀ i j, i ∉ S ∨ j ∉ S → U i j = 0)
    (a u b : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hV : ∀ i ∈ S, ∀ j ∈ S, ‖V i j‖ ≤ a)
    (hUb : ∀ i j, ‖U i j‖ ≤ u)
    (hW : ∀ i ∈ S, ∀ j ∈ S, ‖W i j‖ ≤ b)
    (i j : n) (hi : i ∈ S) (hj : j ∈ S) :
    ‖(V*U*W) i j‖ ≤ ((S.card : ℝ)^2*u)*a*b := by
  rw [supported_sandwich_entry V U W S hU i j]
  apply (norm_sum_le _ _).trans
  calc
    (∑ v ∈ S, ‖∑ w ∈ S, V i w*U w v*W v j‖) ≤ ∑ _v ∈ S, ∑ _w ∈ S, a*u*b := by
      apply Finset.sum_le_sum
      intro v hv
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro w hw
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hV i hi w hw) (hUb w v) (norm_nonneg _) ha))
        (hW v hv j hj) (norm_nonneg _) (mul_nonneg ha hu))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- Exact homogeneity allows a local long-block size `Z≥0`, with no
artificial lower bound or extra constant term. -/
theorem norm_eval_restricted_homogeneous {n A : Type*} [Fintype n] [NormedRing A]
    (e : SupportedResolventWord) (r : ℕ) (he : Homogeneous e r)
    (G : Bool → Matrix n n A) (Y : Matrix n n A) (U : Bool → Matrix n n A)
    (S : Finset n) (M D Z : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hG : ∀ b i, i ∈ S → ∀ j ∈ S, ‖G b i j‖ ≤ M)
    (hY : ∀ i ∈ S, ∀ j ∈ S, ‖Y i j‖ ≤ Z)
    (hU : ∀ b i j, i ∉ S ∨ j ∉ S → U b i j = 0)
    (hUb : ∀ b i j, ‖U b i j‖ ≤ D)
    (i j : n) (hi : i ∈ S) (hj : j ∈ S) :
    ‖eval G Y U e i j‖ ≤ boundConstant M ((S.card : ℝ)^2*D) e * Z^r := by
  induction he generalizing i j with
  | zero r => simp [eval,boundConstant]
  | single b => simpa [eval,boundConstant] using hG b i hi j hj
  | regular => simpa [eval,boundConstant] using hY i hi j hj
  | add he hf ihe ihf =>
    apply (norm_add_le _ _).trans
    simpa only [boundConstant,add_mul] using
      (add_le_add (ihe i j hi hj) (ihf i j hi hj))
  | @join b e f r s he hf ihe ihf =>
    apply (norm_supported_sandwich_restricted (eval G Y U e) (U b) (eval G Y U f) S (hU b)
      (boundConstant M ((S.card : ℝ)^2*D) e * Z^r) D
      (boundConstant M ((S.card : ℝ)^2*D) f * Z^s)
      (mul_nonneg (boundConstant_nonneg _ _ hM (by positivity) e) (pow_nonneg hZ _)) hD
      (fun i hi j hj => ihe i j hi hj) (hUb b) (fun i hi j hj => ihf i j hi hj)
      i j hi hj).trans_eq
    simp only [boundConstant,pow_add]
    ring

/-- Every mixed derivative depends linearly on the local regular-block norm. -/
theorem norm_mixedRegular_restricted {n A : Type*} [Fintype n] [NormedRing A]
    (q : ℕ × ℕ) (G : Bool → Matrix n n A) (Y : Matrix n n A) (U : Bool → Matrix n n A)
    (S : Finset n) (M D Z : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (hZ : 0 ≤ Z)
    (hG : ∀ b i, i ∈ S → ∀ j ∈ S, ‖G b i j‖ ≤ M)
    (hY : ∀ i ∈ S, ∀ j ∈ S, ‖Y i j‖ ≤ Z)
    (hU : ∀ b i j, i ∉ S ∨ j ∉ S → U b i j = 0)
    (hUb : ∀ b i j, ‖U b i j‖ ≤ D)
    (i j : n) (hi : i ∈ S) (hj : j ∈ S) :
    ‖eval G Y U (mixedRegular q) i j‖ ≤
      boundConstant M ((S.card : ℝ)^2*D) (mixedRegular q) * Z := by
  simpa only [pow_one] using norm_eval_restricted_homogeneous _ 1 (mixedRegular_homogeneous q)
    G Y U S M D Z hM hD hZ hG hY hU hUb i j hi hj

end SupportedResolventWord

section SupportedTrace
variable {n A : Type*} [Fintype n] [NormedRing A] [NormedAlgebra ℂ A]

/-- Cutting at a supported external direction confines both endpoints of
the remaining word to the same fixed set of physical sites. -/
theorem trace_supported_direction (U T : Matrix n n A) (S : Finset n)
    (hU : ∀ i j, i ∉ S ∨ j ∉ S → U i j = 0) :
    Matrix.trace (U*T) = ∑ i ∈ S, ∑ j ∈ S, U i j * T j i := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Eq.trans (Finset.sum_subset (Finset.subset_univ S) ?_).symm
  · apply Finset.sum_congr rfl
    intro i hi
    apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro j _ hj
    rw [hU i j (Or.inr hj),zero_mul]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [hU i j (Or.inl hi),zero_mul]

/-- A supported trace uses only restricted block bounds and costs the square
of the support size, never the ambient physical dimension. -/
theorem norm_supported_direction_trace_le (φ : A →L[ℂ] ℂ)
    (U T : Matrix n n A) (S : Finset n)
    (hU : ∀ i j, i ∉ S ∨ j ∉ S → U i j = 0)
    (D Z : ℝ) (hD : 0 ≤ D)
    (hUb : ∀ i j, ‖U i j‖ ≤ D)
    (hT : ∀ i ∈ S, ∀ j ∈ S, ‖T i j‖ ≤ Z) :
    ‖φ (Matrix.trace (U*T))‖ ≤ (S.card : ℝ)^2 * ‖φ‖ * D * Z := by
  rw [trace_supported_direction U T S hU]
  simp only [map_sum]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i ∈ S, ‖∑ j ∈ S, φ (U i j*T j i)‖) ≤ ∑ _i ∈ S, ∑ _j ∈ S, ‖φ‖*D*Z := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      exact (φ.le_opNorm _).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans (mul_le_mul (hUb i j) (hT j hj i hi) (norm_nonneg _) hD))
          (norm_nonneg φ))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- Linear local-block control of every actual mixed derivative word after
the external supported direction has been inserted. -/
theorem norm_normalized_supported_mixed_trace_le (φ : A →L[ℂ] ℂ)
    (q : ℕ × ℕ) (G : Bool → Matrix n n A) (Y V : Matrix n n A)
    (U : Bool → Matrix n n A) (S : Finset n) (N : ℕ) (M D D₀ Z : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hD₀ : 0 ≤ D₀) (hZ : 0 ≤ Z)
    (hG : ∀ b i, i ∈ S → ∀ j ∈ S, ‖G b i j‖ ≤ M)
    (hY : ∀ i ∈ S, ∀ j ∈ S, ‖Y i j‖ ≤ Z)
    (hU : ∀ b i j, i ∉ S ∨ j ∉ S → U b i j = 0)
    (hUb : ∀ b i j, ‖U b i j‖ ≤ D)
    (hV : ∀ i j, i ∉ S ∨ j ∉ S → V i j = 0) (hVb : ∀ i j, ‖V i j‖ ≤ D₀) :
    ‖(N : ℂ)⁻¹ * φ (Matrix.trace (V *
      SupportedResolventWord.eval G Y U (SupportedResolventWord.mixedRegular q)))‖ ≤
      ((N : ℝ)⁻¹ * ((S.card : ℝ)^2 * ‖φ‖ * D₀ *
        SupportedResolventWord.boundConstant M ((S.card : ℝ)^2*D)
          (SupportedResolventWord.mixedRegular q))) * Z := by
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_supported_direction_trace_le φ V _ S hV D₀ _ hD₀ hVb
    (fun i hi j hj => SupportedResolventWord.norm_mixedRegular_restricted q G Y U S M D Z
      hM hD hZ hG hY hU hUb i j hi hj)) (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
  ring

end SupportedTrace

section LocalEnergy
variable {n A : Type*} [Fintype n] [NormedAddCommGroup A]

/-- The four possible endpoints of the unique regular block. -/
def twoSiteBlockNorm (Y : Matrix n n A) (i j : n) : ℝ :=
  (‖Y i i‖ + ‖Y j j‖) + (‖Y i j‖ + ‖Y j i‖)

theorem twoSiteBlockNorm_nonneg (Y : Matrix n n A) (i j : n) : 0 ≤ twoSiteBlockNorm Y i j := by
  unfold twoSiteBlockNorm
  positivity

/-- Summing the four local blocks costs at most one physical dimension.
This is the repeated-diagonal-block mechanism in (3.44). -/
theorem twoSiteBlockNorm_square_sum_le (Y : Matrix n n A) :
    (∑ i, ∑ j, twoSiteBlockNorm Y i j ^ 2) ≤
      8 * ((Fintype.card n : ℝ)+1) * physicalBlockEnergy Y := by
  have hcross : (∑ i, ∑ j, (‖Y i j‖+‖Y j i‖)^2) ≤ 4*physicalBlockEnergy Y := by
    calc
      _ ≤ ∑ i, ∑ j, 2*(‖Y i j‖^2+‖Y j i‖^2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
          nlinarith [sq_nonneg (‖Y i j‖-‖Y j i‖)]))
      _ = _ := by
        simp only [Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i j => ‖Y j i‖^2)]
        unfold physicalBlockEnergy
        ring
  calc
    _ ≤ ∑ i, ∑ j, (2*(‖Y i i‖+‖Y j j‖)^2 + 2*(‖Y i j‖+‖Y j i‖)^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        dsimp only [twoSiteBlockNorm]
        nlinarith [sq_nonneg ((‖Y i i‖+‖Y j j‖)-(‖Y i j‖+‖Y j i‖))]))
    _ = 2*(∑ i, ∑ j, (‖Y i i‖+‖Y j j‖)^2) +
        2*(∑ i, ∑ j, (‖Y i j‖+‖Y j i‖)^2) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
    _ ≤ _ := by nlinarith [two_endpoint_diagonal_square_sum_le Y]

/-- Any finite derivative with the proved local cut bound inherits the
Hilbert--Schmidt square-sum bound, retaining the exact normalization. -/
theorem local_cut_square_sum_le (f : n → n → ℂ) (Y : Matrix n n A) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ i j, ‖f i j‖ ≤ C*twoSiteBlockNorm Y i j) :
    (∑ i, ∑ j, ‖f i j‖^2) ≤ C^2 * (8*((Fintype.card n : ℝ)+1)*physicalBlockEnergy Y) := by
  calc
    _ ≤ ∑ i, ∑ j, C^2*twoSiteBlockNorm Y i j^2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf i j) 2))
    _ = C^2 * (∑ i, ∑ j, twoSiteBlockNorm Y i j^2) := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (twoSiteBlockNorm_square_sum_le Y) (sq_nonneg C)

end LocalEnergy
end PolynomialWigner
