import PolynomialWigner_Paper.Price
import PolynomialWigner_Paper.CostGrowth
import PolynomialWigner_Paper.PairTargets

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d k N : ℕ}
set_option maxHeartbeats 1150000

theorem priceGrowth (P : Pencil k d) {C : ℝ → ℝ} (hC : CutoffPolynomialBound C)
    (M : ℝ) (r m n : ℕ) :
    CutoffPolynomialBound (fun R => price P (C R) M r m n * R^(m+n)) := by
  have ht := (CutoffPolynomialBound.const ((2:ℝ)^r)).mul (baseGrowth P hC M r)
  unfold price
  dsimp only
  repeat' first | exact ht | exact growthId | exact CutoffPolynomialBound.const _ |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow

theorem testsRough {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (M : ℝ) (r m n : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ s : ℕ, ∀ N : ℕ, 0 < N → ∀ z w : ℂ, 1 ≤ (N:ℝ)*height z w →
      |z.im| ≤ 1 → |w.im| ≤ 1 → ‖P.constant z‖ ≤ M →
      ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M → ∀ v, ∀ q ∈ cumulantRectangle (r,r), ∀ x : Config k N,
        ‖tests P z w A B m n v q x‖ ≤ b * scaledEntryEnvelope N x ^ s := by
  obtain ⟨C,hC,h⟩ := roughPoint S hp
  obtain ⟨b,hb,s,hs⟩ := priceGrowth P hC M (2*r) m n
  refine ⟨b,hb,s,?_⟩
  intro N hn z w hη hz hw hc A B ha hb' v q hq x
  have h1 := hη.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have h2 := hη.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg N))
  have he (u : ℂ) (hu : 1 ≤ (N:ℝ)*|u.im|) : u.im ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hu) (Nat.cast_nonneg _))
  have hh : ∀ i, Point (invs (input P z w x) i) 1 (C (scaledEntryEnvelope N x)) := by
    rintro (_|_)
    · exact h N hn x z h1 hz
    · exact h N hn x w h2 hw
  have hn' : 1 ≤ (N:ℝ)*1 := by rw [mul_one]; exact_mod_cast hn
  apply (testsPrice P z A B w (S.realizes hp) (he z h1) (he w h2) x hh hn' ha hb' hc
    r m n v q hq).trans
  apply le_trans _ (hs _ (scaledEntryEnvelope_one_le hn x))
  simp only [abs_mul,abs_pow,abs_of_nonneg (zero_le_one.trans (scaledEntryEnvelope_one_le hn x))]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (natCast_le_scaledEntryEnvelope x) _)
    (by positivity) (abs_nonneg _)

theorem heightScale {γ η : ℝ} (hn : 0 < N) (hg : 0 ≤ γ) (hl : (N:ℝ)^(γ-1) ≤ η) :
    1 ≤ (N:ℝ)*η := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N))
  rw [Real.rpow_sub (by positivity),Real.rpow_one,mul_div_cancel₀ _ (by positivity)]
  exact Real.one_le_rpow h hg

def spectralCap (P : Pencil k d) (E r M : ℝ) :=
  max M (‖P.K₀‖ + (r+|E|+1)*‖distinguished d‖)

theorem constantCap (P : Pencil k d) {E r : ℝ} (M : ℝ) (z : ℂ) (h : |z.re-E| ≤ r)
    (hz : |z.im| ≤ 1) : ‖P.constant z‖ ≤ spectralCap P E r M := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  apply le_trans _ (le_max_right _ _)
  have hh : ‖z‖ ≤ r+|E|+1 := by
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    exact add_le_add ((abs_sub_abs_le_abs_sub _ _).trans h |> sub_le_iff_le_add.mp) hz
  gcongr

#print axioms testsRough
end PolynomialWigner.Paper45
