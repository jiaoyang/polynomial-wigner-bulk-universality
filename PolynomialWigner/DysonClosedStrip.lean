import PolynomialWigner.DysonBoundaryExceptional

/-! Patching an actual analytic boundary continuation to the physical upper
branch produces a continuous matrix family on a smaller closed vertical strip. -/

noncomputable section
open Filter
open scoped Topology
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {L : Pencil k d}

/-- Use the physical branch above the real line and the selected local
analytic continuation on and below it. -/
def patchedUpperBranch (D : DysonData L) (F : ℂ → InternalMatrix d) (w : ℂ) : InternalMatrix d :=
  if 0 < w.im then D.M w else F w

@[simp] theorem patchedUpperBranch_of_pos (D : DysonData L) (F : ℂ → InternalMatrix d)
    (w : ℂ) (hw : 0 < w.im) : patchedUpperBranch D F w = D.M w := by
  simp only [patchedUpperBranch, if_pos hw]

/-- The local analytic continuation and a zero-free stability strip give a
continuous closed-strip extension with nonzero stability determinant everywhere. -/
theorem exists_continuous_closed_strip_patch (D : DysonData L) (hHol : UpperHolomorphic D)
    (E δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hStrip : ∀ w : ℂ, |w.re - E| < δ₀ → 0 < w.im →
      L.stabilityDeterminant (D.M w) (D.M w) ≠ 0)
    (F : ℂ → InternalMatrix d) (hF : AnalyticAt ℂ F E)
    (hAgree : ∀ᶠ w : ℂ in 𝓝 (E : ℂ), 0 < w.im → D.M w = F w)
    (hStable : Function.Injective (L.stability (F E) (F E))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      ContinuousOn (patchedUpperBranch D F) {w : ℂ | |w.re - E| ≤ δ ∧ 0 ≤ w.im} ∧
      (∀ w : ℂ, |w.re - E| ≤ δ → 0 ≤ w.im →
        L.stabilityDeterminant (patchedUpperBranch D F w) (patchedUpperBranch D F w) ≠ 0) := by
  have hDetCont : ContinuousAt (fun w => L.stabilityDeterminant (F w) (F w)) E :=
    (analyticAt_matrix_det (analyticAt_fieldStabilityMatrix L.K hF hF)).continuousAt
  have hGood : ∀ᶠ w : ℂ in 𝓝 (E : ℂ), ContinuousAt F w ∧
      (0 < w.im → D.M w = F w) ∧ L.stabilityDeterminant (F w) (F w) ≠ 0 :=
    hF.eventually_continuousAt.and (hAgree.and
      (hDetCont.eventually_ne (L.stabilityDeterminant_ne_zero _ _ hStable)))
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff.mp hGood
  let δ := min δ₀ r / 2
  have hMin : 0 < min δ₀ r := lt_min hδ₀ hr
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hHalf : δ < min δ₀ r := by dsimp [δ]; linarith
  have hδ₀' : δ < δ₀ := hHalf.trans_le (min_le_left _ _)
  have hδr : δ < r := hHalf.trans_le (min_le_right _ _)
  have hBoundaryBall : ∀ w : ℂ, |w.re - E| ≤ δ → w.im = 0 → dist w (E : ℂ) < r := by
    intro w hRe hIm
    have hw : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hIm]
    have hdist : dist w (E : ℂ) = |w.re - E| := by
      conv_lhs => rw [hw]
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist]
    exact hRe.trans_lt hδr
  refine ⟨δ, hδ, hδ₀', ?_, ?_⟩
  · intro w hw
    by_cases hPos : 0 < w.im
    · have heq : patchedUpperBranch D F =ᶠ[𝓝 w] D.M := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hPos] with v hv
        exact patchedUpperBranch_of_pos D F v hv
      exact ((hHol w hPos).continuousAt.congr heq.symm).continuousWithinAt
    · have hIm : w.im = 0 := le_antisymm (not_lt.mp hPos) hw.2
      have hwBall := hBoundaryBall w hw.1 hIm
      have heq : patchedUpperBranch D F =ᶠ[𝓝 w] F := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hwBall)] with v hv
        dsimp only [patchedUpperBranch]
        split_ifs with hvPos
        · exact (hBall (Metric.mem_ball.mp hv)).2.1 hvPos
        · rfl
      exact ((hBall hwBall).1.congr heq.symm).continuousWithinAt
  · intro w hwRe hwIm
    by_cases hPos : 0 < w.im
    · rw [patchedUpperBranch_of_pos D F w hPos]
      exact hStrip w (hwRe.trans_lt hδ₀') hPos
    · have hIm : w.im = 0 := le_antisymm (not_lt.mp hPos) hwIm
      simp only [patchedUpperBranch, if_neg hPos]
      exact (hBall (hBoundaryBall w hwRe hIm)).2.2

/-- The closed-strip patching data are obtained outside a finite exceptional
set, with every algebraic relation and boundary continuation proved. -/
theorem upper_dyson_finite_closed_strip_exceptional_set (D : DysonData L)
    (hHol : UpperHolomorphic D) (z : ℂ) (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℂ → InternalMatrix d,
        ContinuousOn M {w : ℂ | |w.re - E| ≤ δ ∧ 0 ≤ w.im} ∧
        (∀ w : ℂ, 0 < w.im → M w = D.M w) ∧
        (∀ w : ℂ, |w.re - E| ≤ δ → 0 ≤ w.im →
          L.stabilityDeterminant (M w) (M w) ≠ 0) := by
  obtain ⟨exceptional, hFin, h⟩ := upper_dyson_finite_stable_boundary_exceptional_set D hHol z hz hStable
  refine ⟨exceptional, hFin, fun E hE => ?_⟩
  obtain ⟨⟨F, hF, hAgree, hFStable⟩, δ₀, hδ₀, hStrip⟩ := h E hE
  obtain ⟨δ, hδ, _, hCont, hDet⟩ :=
    exists_continuous_closed_strip_patch D hHol E δ₀ hδ₀ hStrip F hF hAgree hFStable
  exact ⟨δ, hδ, patchedUpperBranch D F, hCont,
    fun w hw => patchedUpperBranch_of_pos D F w hw, hDet⟩

end PolynomialWigner
