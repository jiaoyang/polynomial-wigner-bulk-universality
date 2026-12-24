import PolynomialWigner_Paper.TestGrowth

/-! A.1, summed Taylor remainder. The mixed cumulants are those of the
two real coordinates. Both the linear factor and the derivatives transform
by directionComponents and alongComponents. The powers (p-1,p) give the
moment test, and (0,0) gives the unweighted test. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1200000

theorem entryRemainder {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ] (E : ℝ)
    (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ, ∀ m n D : ℕ,
    let L := truncation (m+n) D
    ∀ᶠ N : ℕ in atTop, ∀ z w : ℂ, Pair E r 1 γ N z w →
      ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
        (∑ v : Coord k N, ‖remainder W L (tests P z w A B m n) v‖) ≤ ((N:ℝ)^D)⁻¹ := by
  obtain ⟨r,C,hr',_,ht⟩ := taylorEvent S hp W E hr
  refine ⟨r,hr',?_⟩
  intro γ hg hg' M m n D L
  obtain ⟨G,hG,hprob,hpt⟩ := ht γ hg hg'
  let M' := spectralCap P E r M
  obtain ⟨b,hb,s,hs⟩ := testsRough S hp M' (L+1) m n
  let u := price P C M' (2*(L+1)) m n
  have hx := uniformResidual W G hG hprob (m+n) D s b |u| hb (abs_nonneg _)
  filter_upwards [hx,eventually_gt_atTop 0] with N hN hn
  rintro z w ⟨hre,hz,hzn,hwn,hη,hz',hw'⟩ A B ha hb'
  have he := heightScale hn hg.le hη
  have hc := constantCap P M z hz hz'
  have hB : ‖B‖ ≤ M' := hb'.trans (le_max_left _ _)
  apply hN _ (genuineTests P z w (S.realizes hp) hzn hwn A B m n)
    (hs N hn z w he hz' hw' hc A B ha hB)
  intro v q hq ω hω t hunit
  have hz0 := hpt N ω hω v.1 t hunit z hz (hη.trans (min_le_left _ _)) hz'
  have hw0 := hpt N ω hω v.1 t hunit w (by rwa [← hre]) (hη.trans (min_le_right _ _)) hw'
  let x := contractEntry v.1 (W.entryTuple N ω) t
  have h : ∀ i, Point (invs (input P z w x) i) (height z w) C := by
    have ht : 0 < height z w := lt_min (abs_pos.mpr hzn) (abs_pos.mpr hwn)
    rintro (_|_)
    · exact hz0.1.toPoint.lower ht (min_le_left _ _)
    · exact hw0.1.toPoint.lower ht (min_le_right _ _)
  exact (testsPrice P z A B w (S.realizes hp) hzn hwn x h he ha hB hc (L+1) m n v q hq).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

#print axioms entryRemainder
end PolynomialWigner.Paper45
