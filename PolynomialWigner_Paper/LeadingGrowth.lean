import PolynomialWigner_Paper.IntegrationByParts

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M V : ℝ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1150000

def leadingCost (C M V : ℝ) (j : ℕ) :=
  |correctionCost P C M V * chainConstant d C| + |powerCost W P C M j|

theorem leadingPoint (m n : ℕ) (L : PairMatrix d N) (hL : Valid L) (hn : 0 < N)
    (h : ∀ s, Point (invs L s) η C) (he : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (hv : 0 ≤ V) (hv' : ∀ a i, W.diagonalVarianceProfile N a i ≤ V) :
    ‖leading W P z A B m n L‖ ≤ leadingCost W P C M V (m+n) *
      (psi N η * ‖fluctuation P z A B L‖^(m+n) +
        psi N η^2 * ‖fluctuation P z A B L‖^(m+n-1)) := by
  have hψ : 0 ≤ psi N η := by have := (h false).pos; unfold psi; positivity
  apply (norm_add_le _ _).trans
  rw [norm_mul,powersNorm,mul_add,← mul_assoc,← mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (correctionEstimate W P A B L h ha hb hv hv').trans
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) hψ
  apply (powerEstimate W P z A B hL h hn he ha hb hz m n).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (by positivity)) (by positivity)

theorem leadingGrowth {C : ℝ → ℝ} (h : CutoffPolynomialBound C) (M V : ℝ) (j : ℕ) :
    CutoffPolynomialBound (fun R => leadingCost W P (C R) M V j *
      (|rawCost P (C R) M|^j + |rawCost P (C R) M|^(j-1))) := by
  have hg := chainGrowth h d
  have hb := baseGrowth P h M 1
  have hr := (rawGrowth P h M).abs
  unfold leadingCost correctionCost powerCost
  repeat' first | exact hg | exact hb | exact hr | exact CutoffPolynomialBound.const _ |
    apply CutoffPolynomialBound.mul | apply CutoffPolynomialBound.pow |
    apply CutoffPolynomialBound.add | apply CutoffPolynomialBound.abs

theorem leadingRough {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : T.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (M V : ℝ) (hv : 0 ≤ V) (hv' : ∀ N, 0 < N → ∀ a i, W.diagonalVarianceProfile N a i ≤ V)
    (m n : ℕ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ s : ℕ, ∀ N : ℕ, 0 < N → ∀ z w : ℂ, 1 ≤ (N:ℝ)*height z w →
      |z.im| ≤ 1 → |w.im| ≤ 1 → ‖T.constant z‖ ≤ M →
      ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M → ∀ ω,
        ‖leadingAt W T z w A B N m n ω‖ ≤ b * scaledEntryEnvelope N (W.entryTuple N ω) ^ s := by
  obtain ⟨C,hC,h⟩ := roughPoint S hp
  obtain ⟨b,hb,s,hs⟩ := leadingGrowth W T hC M V (m+n)
  refine ⟨b,hb,s,?_⟩
  intro N hn z w hη hz hw hc A B ha hb' ω
  let x := W.entryTuple N ω
  let L := input T z w x
  let R := scaledEntryEnvelope N x
  have h1 := hη.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have h2 := hη.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg N))
  have he (u : ℂ) (hu : 1 ≤ (N:ℝ)*|u.im|) : u.im ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hu) (Nat.cast_nonneg _))
  have hh : ∀ i, Point (invs L i) 1 (C R) := by
    rintro (_|_)
    · exact h N hn x z h1 hz
    · exact h N hn x w h2 hw
  have hn' : 1 ≤ (N:ℝ)*1 := by rw [mul_one]; exact_mod_cast hn
  have hψ : psi N 1 ≤ 1 := div_le_self zero_le_one (by simpa using hn')
  have hψ' : psi N 1 ^ 2 ≤ 1 := pow_le_one₀ (by unfold psi; positivity) hψ
  have hy := rawBound T z A B _ hh ha hb' hc
  rw [div_one] at hy
  have hy' := hy.trans (le_abs_self _)
  apply (leadingPoint W T z A B m n L (inputValid T z w (S.realizes hp) (he z h1) (he w h2) x)
    hn hh hn' ha hb' hc hv (hv' N hn)).trans
  apply le_trans _ ((le_abs_self _).trans (hs R (scaledEntryEnvelope_one_le hn x)))
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ leadingCost W T (C R) M V (m+n) by
    unfold leadingCost; positivity)
  apply add_le_add
  · exact (mul_le_of_le_one_left (by positivity) hψ).trans (pow_le_pow_left₀ (norm_nonneg _) hy' _)
  · exact (mul_le_of_le_one_left (by positivity) hψ').trans (pow_le_pow_left₀ (norm_nonneg _) hy' _)

#print axioms leadingRough
end PolynomialWigner.Paper45
