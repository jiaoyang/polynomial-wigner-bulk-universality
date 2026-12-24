import PolynomialWigner_Paper.MomentIdentity

noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 1200000

include hr in
theorem leadingMean :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ, ∀ m n : ℕ,
    ∃ H : ℝ, 0 ≤ H ∧ ∀ D : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
      ‖leadMean W P N z w A B m n‖ ≤ H *
        (psi N (height z w) * moment W P N z w A B (m+n) +
          psi N (height z w)^2 * moment W P N z w A B (m+n-1)) + ((N:ℝ)^D)⁻¹ := by
  obtain ⟨r,C,ha,_,h⟩ := pairEvent S hp W E hr
  obtain ⟨V,hv,hv'⟩ := W.diagonalVarianceProfile_uniform_bound
  refine ⟨r,ha,?_⟩
  intro γ hg hg' M m n
  obtain ⟨G,hG,hpt⟩ := h γ hg hg'
  let M' := spectralCap P E r M
  let H := leadingCost W P C M' V (m+n)
  have hH : 0 ≤ H := by unfold H leadingCost; positivity
  obtain ⟨b,hb,s,hs⟩ := leadingRough W S hp M' V hv hv' m n
  refine ⟨H,hH,?_⟩
  intro D
  filter_upwards [uniformTail W hG hb s D,eventually_gt_atTop 0] with N hu hn
  intro z w hzw A B hA hB
  have hpt' ω (hω : ω ∈ G N) := hpt N ω hω z w hzw
  rcases hzw with ⟨_,hz,h1,h2,hη,hz',hw'⟩
  have he : 0 < height z w := lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)
  have hc := constantCap P M z hz hz'
  have hB' : ‖B‖ ≤ M' := hB.trans (le_max_left _ _)
  have hN := heightScale hn hg.le hη
  have hi := observablePowers W S hp hn hN hz' hw' hc hA hB'
  let x := psi N (height z w)
  have hx : 0 ≤ x := by unfold x psi; positivity
  have hu' := hu _ (leadingMeas W P z w A B (S.realizes hp) h1 h2 m n hn)
    (hs N hn z w hN hz' hw' hc A B hA hB')
  let Y := Yobs W P N z w A B
  let B' := fun ω => H * (x * ‖Y ω‖^(m+n) + x^2 * ‖Y ω‖^(m+n-1))
  have h3 := (hi (m+n)).const_mul x
  have h4 := (hi (m+n-1)).const_mul (x^2)
  have hh := hu' B' ((h3.add h4).const_mul H) (fun ω => by unfold B'; positivity)
    (fun ω hω => leadingPoint W P z A B m n _ (inputValid P z w (S.realizes hp) h1 h2 _)
      hn (hpt' ω hω) hN hA hB' hc hv (hv' N hn))
  unfold B' Y at hh
  rw [integral_const_mul,integral_add h3 h4,integral_const_mul,integral_const_mul] at hh
  exact hh

theorem evenWeight (y : ℂ) (m : ℕ) :
    y * powers m (m+1) y = (‖y‖^(2*(m+1)) : ℝ) := by
  rw [powers,← mul_assoc,mul_comm y,← pow_succ,← mul_pow,Complex.star_def,Complex.mul_conj',pow_mul]
  simp

omit [IsProbabilityMeasure μ] in
theorem evenMean (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (m : ℕ) :
    ‖weightedMean W P N z w A B m (m+1)‖ = moment W P N z w A B (2*(m+1)) := by
  unfold weightedMean moment
  simp only [evenWeight,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (integral_nonneg fun _ => by positivity)

#print axioms leadingMean
#print axioms evenMean
end PolynomialWigner.Paper45
