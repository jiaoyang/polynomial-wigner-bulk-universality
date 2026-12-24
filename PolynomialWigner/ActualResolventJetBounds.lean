import PolynomialWigner.ActualJetMajorants

/-! Dimension-uniform derivative majorants for the actual pencil observables. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- An explicit derivative-order constant, independent of physical dimension. -/
def actualResolventJetConstant {d : ℕ} (M K : ℝ) (B D : InternalMatrix d) (q : ℕ × ℕ) : ℝ :=
  (∑ a, ∑ b, ‖D a b‖) *
    SupportedResolventWord.boundConstant M (((2*(d+1) : ℕ) : ℝ)^2*(2*K))
      (SupportedResolventWord.mixedRegular q) * max 1 (M^2*(∑ a, ∑ b, ‖B a b‖))

/-- The derivative constant for a general scalar linear observable. -/
def actualWordJetConstant {d : ℕ} (M K CB P : ℝ) (q : ℕ × ℕ) : ℝ :=
  P * SupportedResolventWord.boundConstant M (((2*(d+1) : ℕ) : ℝ)^2*(2*K))
    (SupportedResolventWord.mixedRegular q) * max 1 (M^2*CB)

theorem actualWordJetConstant_nonneg {d : ℕ} (M K CB P : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) :
    0 ≤ actualWordJetConstant (d := d) M K CB P q := by
  unfold actualWordJetConstant
  exact mul_nonneg (mul_nonneg hP (SupportedResolventWord.boundConstant_nonneg _ _ hM
    (by positivity) _)) (le_trans zero_le_one (le_max_left _ _))

namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- The actual projected two-resolvent jet satisfies an order-independent
`N` growth bound on a one-resolvent entry-bound event. All support, inverse,
and observable hypotheses are derived from the evaluated pencil itself. -/
theorem frozen_projected_jet_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (ha : a.2.1.1 < a.2.1.2) (y₀ : OtherEntry a → ℂ)
    (hy : ∀ r i, (replaceEntry a 0 y₀ (r,⟨(i,i),le_rfl⟩)).im = 0)
    (B D : InternalMatrix d) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ (s : Bool) i j,
      ‖((L.evaluate (if s then zt else zs)
        (matricesFromEntries (replaceEntry a (⟨x,y⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M) :
    ‖(L.frozenTwoResolventJet p hL zs zt hs ht a ha y₀ hy
      (physicalBlocks.symm (physicalLift B))
      (projectedPhysicalTrace (N : ℂ)⁻¹ D)).value q x y‖ ≤
        actualResolventJetConstant M K B D q * N := by
  let Ls := L.evaluate zs (matricesFromEntries (replaceEntry a 0 y₀))
  let Lt := L.evaluate zt (matricesFromEntries (replaceEntry a 0 y₀))
  let U := L.actualEntryDirections a
  let φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ :=
    projectedPhysicalTrace (N : ℂ)⁻¹ D
  let F := L.frozenTwoResolventJet p hL zs zt hs ht a ha y₀ hy
    (physicalBlocks.symm (physicalLift B)) φ
  have hunit : ∀ (s t : ℝ) (b : Bool), IsUnit ((if b then Lt else Ls)-s•U false-t•U true) := by
    intro s t b
    have hvalid := L.frozenTwoResolventExpression_valid p hL zs zt hs ht a ha y₀ hy
      (physicalBlocks.symm (physicalLift B)) s t
    cases b
    · exact hvalid.1.1
    · exact hvalid.2
  have hzero : ∀ s t, F.value (0,0) s t =
      φ (SupportedResolventWord.regularPair Ls Lt (physicalBlocks.symm (physicalLift B)) U s t) := by
    intro s t
    rfl
  have hUbound : ∀ b i j, ‖U b i j‖ ≤ 2*K := by
    intro b i j
    exact (L.actualEntryDirections_entry_le a ha b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hG' : ∀ b i j, ‖SupportedResolventWord.inversePair Ls Lt U b x y i j‖ ≤ M := by
    intro b i j
    have he := L.evaluate_replaceEntry (if b then zt else zs) a (⟨x,y⟩ : ℂ) y₀
    have hh := hG b i j
    rw [he] at hh
    cases b <;> simpa only [SupportedResolventWord.inversePair,Ls,Lt,U,actualEntryDirections,
      Bool.false_eq_true,↓reduceIte,Matrix.nonsing_inv_eq_ringInverse] using hh
  have hb := inverse_pencil_jet_order_independent_bound Ls Lt
    (physicalBlocks.symm (physicalLift B)) U hunit φ F hzero (actualEntrySupport (d := d) a)
    N hN M (2*K) (∑ i, ∑ j, ‖B i j‖) (∑ i, ∑ j, ‖D i j‖) hM (by positivity)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    (L.actualEntryDirections_supported a ha) hUbound (internal_lift_entry_norm_sum N B).le
    (fun T A hA hT => projectedPhysicalTrace_entry_bound N hN D T A hA hT) q x y hG'
  apply hb.trans
  unfold actualResolventJetConstant
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  have hword := SupportedResolventWord.boundConstant_mono M
    (((actualEntrySupport (d := d) a).card : ℝ)^2*(2*K)) M
    ((((2*(d+1) : ℕ) : ℝ)^2)*(2*K)) hM (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity))
    (SupportedResolventWord.mixedRegular q)
  gcongr

/-- The actual projected two-resolvent jet satisfies an order-independent
`N` growth bound on a one-resolvent entry-bound event. All support, inverse,
and observable hypotheses are derived from the evaluated pencil itself. -/
theorem hermitian_projected_jet_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (B D : InternalMatrix d) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ (s : Bool) i j,
      ‖((L.evaluate (if s then zt else zs)
        (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M) :
    ‖(L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B))
      (projectedPhysicalTrace (N : ℂ)⁻¹ D)).value q x y‖ ≤
        actualResolventJetConstant M K B D q * N := by
  let Ls := L.evaluate zs (hermitianMatricesFromEntries (replaceEntry a 0 y₀))
  let Lt := L.evaluate zt (hermitianMatricesFromEntries (replaceEntry a 0 y₀))
  let U := L.actualHermitianDirections a
  let φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ :=
    projectedPhysicalTrace (N : ℂ)⁻¹ D
  let F := L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
    (physicalBlocks.symm (physicalLift B)) φ
  have hunit : ∀ (s t : ℝ) (b : Bool), IsUnit ((if b then Lt else Ls)-s•U false-t•U true) := by
    intro s t b
    have hvalid := L.hermitianTwoResolventExpression_valid p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B)) s t
    cases b
    · exact hvalid.1.1
    · exact hvalid.2
  have hzero : ∀ s t, F.value (0,0) s t =
      φ (SupportedResolventWord.regularPair Ls Lt (physicalBlocks.symm (physicalLift B)) U s t) := by
    intro s t
    rfl
  have hUbound : ∀ b i j, ‖U b i j‖ ≤ 2*K := by
    intro b i j
    exact (L.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hG' : ∀ b i j, ‖SupportedResolventWord.inversePair Ls Lt U b x y i j‖ ≤ M := by
    intro b i j
    have he := L.evaluate_hermitianReplaceEntry (if b then zt else zs) a (⟨x,y⟩ : ℂ) y₀
    have hh := hG b i j
    rw [he] at hh
    cases b <;> simpa only [SupportedResolventWord.inversePair,Ls,Lt,U,actualHermitianDirections,
      Bool.false_eq_true,↓reduceIte,Matrix.nonsing_inv_eq_ringInverse] using hh
  have hb := inverse_pencil_jet_order_independent_bound Ls Lt
    (physicalBlocks.symm (physicalLift B)) U hunit φ F hzero (actualEntrySupport (d := d) a)
    N hN M (2*K) (∑ i, ∑ j, ‖B i j‖) (∑ i, ∑ j, ‖D i j‖) hM (by positivity)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
    (L.actualHermitianDirections_supported a) hUbound (internal_lift_entry_norm_sum N B).le
    (fun T A hA hT => projectedPhysicalTrace_entry_bound N hN D T A hA hT) q x y hG'
  apply hb.trans
  unfold actualResolventJetConstant
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  have hword := SupportedResolventWord.boundConstant_mono M
    (((actualEntrySupport (d := d) a).card : ℝ)^2*(2*K)) M
    ((((2*(d+1) : ℕ) : ℝ)^2)*(2*K)) hM (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity))
    (SupportedResolventWord.mixedRegular q)
  gcongr

/-- The actual projected two-resolvent jet satisfies an order-independent
`N` growth bound on a one-resolvent entry-bound event. All support, inverse,
and observable hypotheses are derived from the evaluated pencil itself. -/
theorem hermitian_word_jet_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (B : InternalMatrix d)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ)
    (M K P : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) (hN : 0 < N)
    (hφ : ∀ T A, 0 ≤ A → (∀ i j, ‖T i j‖ ≤ A) → ‖φ T‖ ≤ P*A)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K) (q : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ (s : Bool) i j,
      ‖((L.evaluate (if s then zt else zs)
        (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M) :
    ‖(L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B))
      φ).value q x y‖ ≤
        actualWordJetConstant (d := d) M K (∑ i, ∑ j, ‖B i j‖) P q * N := by
  let Ls := L.evaluate zs (hermitianMatricesFromEntries (replaceEntry a 0 y₀))
  let Lt := L.evaluate zt (hermitianMatricesFromEntries (replaceEntry a 0 y₀))
  let U := L.actualHermitianDirections a
  let F := L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
    (physicalBlocks.symm (physicalLift B)) φ
  have hunit : ∀ (s t : ℝ) (b : Bool), IsUnit ((if b then Lt else Ls)-s•U false-t•U true) := by
    intro s t b
    have hvalid := L.hermitianTwoResolventExpression_valid p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B)) s t
    cases b
    · exact hvalid.1.1
    · exact hvalid.2
  have hzero : ∀ s t, F.value (0,0) s t =
      φ (SupportedResolventWord.regularPair Ls Lt (physicalBlocks.symm (physicalLift B)) U s t) := by
    intro s t
    rfl
  have hUbound : ∀ b i j, ‖U b i j‖ ≤ 2*K := by
    intro b i j
    exact (L.actualHermitianDirections_entry_le a b i j).trans
      (mul_le_mul_of_nonneg_left (hKentries a.1 i.1 j.1) (by norm_num))
  have hG' : ∀ b i j, ‖SupportedResolventWord.inversePair Ls Lt U b x y i j‖ ≤ M := by
    intro b i j
    have he := L.evaluate_hermitianReplaceEntry (if b then zt else zs) a (⟨x,y⟩ : ℂ) y₀
    have hh := hG b i j
    rw [he] at hh
    cases b <;> simpa only [SupportedResolventWord.inversePair,Ls,Lt,U,actualHermitianDirections,
      Bool.false_eq_true,↓reduceIte,Matrix.nonsing_inv_eq_ringInverse] using hh
  have hb := inverse_pencil_jet_order_independent_bound Ls Lt
    (physicalBlocks.symm (physicalLift B)) U hunit φ F hzero (actualEntrySupport (d := d) a)
    N hN M (2*K) (∑ i, ∑ j, ‖B i j‖) P hM (by positivity) hP
    (L.actualHermitianDirections_supported a) hUbound (internal_lift_entry_norm_sum N B).le
    hφ q x y hG'
  apply hb.trans
  unfold actualWordJetConstant
  have hcard : ((actualEntrySupport (d := d) a).card : ℝ) ≤ (2*(d+1) : ℕ) := by
    exact_mod_cast actualEntrySupport_card_le (d := d) a
  have hword := SupportedResolventWord.boundConstant_mono M
    (((actualEntrySupport (d := d) a).card : ℝ)^2*(2*K)) M
    ((((2*(d+1) : ℕ) : ℝ)^2)*(2*K)) hM (by positivity) le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity))
    (SupportedResolventWord.mixedRegular q)
  gcongr

end Pencil
end PolynomialWigner
