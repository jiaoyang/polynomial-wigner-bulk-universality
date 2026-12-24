import PolynomialWigner.SupportedResolventJets
import PolynomialWigner.PhysicalBlocks

/-!
# Derivative bounds with an order-independent dimension exponent

Single-resolvent entry bounds and fixed coordinate support bound all mixed
entry derivatives. Only the original two-resolvent block costs a dimension
factor; subsequent differentiation affects a finite constant alone.
-/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner

section EntryNormBounds
variable {n : Type*} [Fintype n]

/-- An uncut two-resolvent block costs the total entry norm of its fixed
observable only once. -/
theorem norm_two_resolvent_entry_le (G B H : Matrix n n ℂ) (M Q : ℝ)
    (hM : 0 ≤ M) (hG : ∀ i j, ‖G i j‖ ≤ M) (hH : ∀ i j, ‖H i j‖ ≤ M)
    (hB : (∑ i, ∑ j, ‖B i j‖) ≤ Q) (i j : n) : ‖(G*B*H) i j‖ ≤ M^2*Q := by
  simp only [Matrix.mul_apply,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  calc
    (∑ b, ‖∑ a, G i a*B a b*H b j‖) ≤ ∑ b, ∑ a, M^2*‖B a b‖ := by
      apply Finset.sum_le_sum
      intro b hb
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      apply (norm_mul_le _ _).trans
      calc
        ‖G i a*B a b‖*‖H b j‖ ≤ (M*‖B a b‖)*M :=
          mul_le_mul ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (hG i a) (norm_nonneg _)))
            (hH b j) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
        _ = _ := by ring
    _ = M^2*(∑ a, ∑ b, ‖B a b‖) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (sq_nonneg M)

/-- A trace pairing is controlled by the entry norm sum of its deterministic
coefficient and an entrywise bound on the random matrix. -/
theorem norm_trace_pairing_le (D T : Matrix n n ℂ) (P A : ℝ)
    (hD : (∑ i, ∑ j, ‖D i j‖) ≤ P) (hA : 0 ≤ A) (hT : ∀ i j, ‖T i j‖ ≤ A) :
    ‖Matrix.trace (D*T)‖ ≤ P*A := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖∑ j, D i j*T j i‖) ≤ ∑ i, ∑ j, ‖D i j‖*A := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hT j i) (norm_nonneg _))
    _ = (∑ i, ∑ j, ‖D i j‖)*A := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD hA

end EntryNormBounds

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Every mixed derivative of a genuine two-resolvent jet has at most one
power of the physical dimension. The multiplicative constant depends on the
order through a finite supported word and has no additional size dependence. -/
theorem inverse_pencil_jet_order_independent_bound {n : Type*} [Fintype n] [DecidableEq n]
    (Ls Lt B : Matrix n n ℂ) (U : Bool → Matrix n n ℂ)
    (hunit : ∀ (x y : ℝ) (s : Bool), IsUnit ((if s then Lt else Ls)-x•U false-y•U true))
    (φ : Matrix n n ℂ →L[ℝ] ℂ) (F : BivariateSmoothJet)
    (hzero : ∀ x y, F.value (0,0) x y =
      φ (SupportedResolventWord.regularPair Ls Lt B U x y))
    (S : Finset n) (N : ℕ) (hN : 0 < N) (M D CB P : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hU : ∀ s i j, i ∉ S ∨ j ∉ S → U s i j = 0)
    (hUb : ∀ s i j, ‖U s i j‖ ≤ D)
    (hB : (∑ i, ∑ j, ‖B i j‖) ≤ (N : ℝ)*CB)
    (hφ : ∀ T A, 0 ≤ A → (∀ i j, ‖T i j‖ ≤ A) → ‖φ T‖ ≤ P*A)
    (p : ℕ × ℕ) (x y : ℝ)
    (hG : ∀ s i j, ‖SupportedResolventWord.inversePair Ls Lt U s x y i j‖ ≤ M) :
    ‖F.value p x y‖ ≤
      (P * SupportedResolventWord.boundConstant M ((S.card : ℝ)^2*D)
        (SupportedResolventWord.mixedRegular p) * max 1 (M^2*CB)) * N := by
  let Z := max 1 (M^2*CB)*(N : ℝ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hZ : 1 ≤ Z := by dsimp [Z]; nlinarith [le_max_left (1 : ℝ) (M^2*CB)]
  have hlong : ∀ i j, ‖SupportedResolventWord.regularPair Ls Lt B U x y i j‖ ≤ Z := by
    intro i j
    apply (norm_two_resolvent_entry_le _ B _ M ((N : ℝ)*CB) hM (hG false) (hG true) hB i j).trans
    dsimp [Z]
    calc
      M^2*((N : ℝ)*CB) = (M^2*CB)*N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)
  rw [SupportedResolventWord.inverse_pencil_jet_eq_supported Ls Lt B U hunit φ F hzero p x y]
  have hc := SupportedResolventWord.boundConstant_nonneg M ((S.card : ℝ)^2*D) hM (by positivity)
    (SupportedResolventWord.mixedRegular p)
  have he := SupportedResolventWord.norm_eval_entry_le (SupportedResolventWord.mixedRegular p)
    (fun s => SupportedResolventWord.inversePair Ls Lt U s x y)
    (SupportedResolventWord.regularPair Ls Lt B U x y) U S M D Z hM hD hZ hG hlong hU hUb
  apply (hφ _ _ (mul_nonneg hc (pow_nonneg (zero_le_one.trans hZ) _)) he).trans
  calc
    _ ≤ P*(SupportedResolventWord.boundConstant M ((S.card : ℝ)^2*D)
        (SupportedResolventWord.mixedRegular p)*Z) := by
      apply mul_le_mul_of_nonneg_left _ hP
      apply mul_le_mul_of_nonneg_left _ hc
      simpa only [pow_one] using pow_le_pow_right₀ hZ (SupportedResolventWord.mixedRegular_degree p)
    _ = _ := by dsimp [Z]; ring

end PolynomialWigner
