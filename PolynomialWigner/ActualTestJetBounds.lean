import PolynomialWigner.ActualCoefficientJetBounds

/-! Local Taylor-box majorants derived from actual one-resolvent bounds. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem actualWordJetConstant_mono {d : ℕ} (M K CB CB' P P' : ℝ) (q : ℕ × ℕ)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) (hCB : CB ≤ CB') (hPP : P ≤ P') :
    actualWordJetConstant (d := d) M K CB P q ≤ actualWordJetConstant (d := d) M K CB' P' q := by
  unfold actualWordJetConstant
  have hc := SupportedResolventWord.boundConstant_nonneg M
    (((2*(d+1) : ℕ) : ℝ)^2*(2*K)) hM (by positivity) (SupportedResolventWord.mixedRegular q)
  have hP' : 0 ≤ P' := hP.trans hPP
  gcongr

namespace SmoothTestExpression

/-- A finite sum over all derivatives required by the rectangular Taylor
formula. Its dimension exponent is the degree of the original test polynomial. -/
def derivativeBudget (C : (ℕ × ℕ) → ℝ) (e : SmoothTestExpression) (L : ℕ) : ℝ :=
  ∑ q ∈ cumulantRectangle (L+1,L+1), jetBoundConstant (fun _ => C) (mixedDerivative e q)

theorem derivativeBudget_nonneg (C : (ℕ × ℕ) → ℝ) (hC : ∀ q, 0 ≤ C q)
    (e : SmoothTestExpression) (L : ℕ) : 0 ≤ derivativeBudget C e L := by
  apply Finset.sum_nonneg
  intro q hq
  apply jetBoundConstant_nonneg (fun _ => C) (fun _ => True) (fun _ _ => hC)
  induction (mixedDerivative e q) <;> simp_all [usesJets]

/-- One finite majorant controls every derivative in the Taylor rectangle
throughout a replacement box. -/
theorem smoothJet_box_bound (C : (ℕ × ℕ) → ℝ) (hC : ∀ q, 0 ≤ C q)
    (P : BivariateSmoothJet → Prop) (e : SmoothTestExpression) (he : usesJets P e)
    (L : ℕ) (N X Y : ℝ) (hN : 1 ≤ N)
    (hF : ∀ F, P F → ∀ q x y, |x| ≤ |X| → |y| ≤ |Y| →
      ‖F.value q x y‖ ≤ C q*N)
    (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (L+1,L+1))
    (x y : ℝ) (hx : |x| ≤ |X|) (hy : |y| ≤ |Y|) :
    ‖e.smoothJet.value q x y‖ ≤ derivativeBudget C e L * N^traceDegree e := by
  apply (smoothJet_order_independent_bound e P (fun _ => C) N x y hN
    (fun _ _ => hC) he (fun F hF' p => hF F hF' p x y hx hy) q).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hN) _)
  apply Finset.single_le_sum (fun p hp => ?_) hq
  apply jetBoundConstant_nonneg (fun _ => C) (fun _ => True) (fun _ _ => hC)
  induction (mixedDerivative e p) <;> simp_all [usesJets]

end SmoothTestExpression

namespace Pencil
variable {k d N : ℕ} (L : Pencil k d)

/-- Membership in the actual family of globally Hermitian resolvent trace
jets, with deterministic observable constants controlled uniformly. -/
def ActualTraceJetFamily
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ) (CB P : ℝ) (F : BivariateSmoothJet) : Prop :=
  ∃ (B : InternalMatrix d)
    (φ : Matrix (Fin (d+1) × Fin N) (Fin (d+1) × Fin N) ℂ →L[ℝ] ℂ),
    F = L.hermitianTwoResolventJet p hL zs zt hs ht a y₀
      (physicalBlocks.symm (physicalLift B)) φ ∧
    (∑ i, ∑ j, ‖B i j‖) ≤ CB ∧
    ∀ T A, 0 ≤ A → (∀ i j, ‖T i j‖ ≤ A) → ‖φ T‖ ≤ P*A

/-- Actual inverse and fixed-support derivative identities supply the
majorant for every polynomial test built from actual projected traces. -/
theorem hermitian_test_jet_box_bound
    (p : NCPolynomial k) (hL : L.Realizes p) (zs zt : ℂ) (hs : zs.im ≠ 0) (ht : zt.im ≠ 0)
    (a : EntryIndex k N) (y₀ : OtherEntry a → ℂ)
    (M K CB P : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hP : 0 ≤ P) (hN : 0 < N)
    (hKentries : ∀ r i j, ‖L.K r i j‖ ≤ K)
    (e : SmoothTestExpression)
    (he : e.usesJets (L.ActualTraceJetFamily p hL zs zt hs ht a y₀ CB P))
    (ℓ : ℕ) (X Y : ℝ)
    (hG : ∀ x y, |x| ≤ |X| → |y| ≤ |Y| → ∀ (s : Bool) i j,
      ‖((L.evaluate (if s then zt else zs)
        (hermitianMatricesFromEntries (replaceEntry a (⟨x,y⟩ : ℂ) y₀)))⁻¹) i j‖ ≤ M)
    (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (ℓ+1,ℓ+1))
    (x y : ℝ) (hx : |x| ≤ |X|) (hy : |y| ≤ |Y|) :
    ‖e.smoothJet.value q x y‖ ≤
      SmoothTestExpression.derivativeBudget (actualWordJetConstant (d := d) M K CB P) e ℓ *
        (N : ℝ)^e.traceDegree := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply SmoothTestExpression.smoothJet_box_bound _
    (fun q => actualWordJetConstant_nonneg M K CB P q hM hK hP) _ e he ℓ N X Y hn
    ?_ q hq x y hx hy
  intro F hF q x y hx hy
  obtain ⟨B,φ,rfl,hB,hφ⟩ := hF
  apply (L.hermitian_word_jet_bound p hL zs zt hs ht a y₀ B φ M K P hM hK hP hN
    hφ hKentries q x y (hG x y hx hy)).trans
  exact mul_le_mul_of_nonneg_right
    (actualWordJetConstant_mono M K _ CB P P q hM hK hP hB le_rfl) (Nat.cast_nonneg _)

end Pencil
end PolynomialWigner
