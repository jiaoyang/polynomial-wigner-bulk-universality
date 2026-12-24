import PolynomialWigner.PolynomialImplicitFunction
import PolynomialWigner.AlgebraicRootBounds
import PolynomialWigner.AlgebraicGermExceptional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Analytic continuation of algebraic upper-half-plane branches

A bounded vertical subsequence supplies a boundary root. The polynomial
implicit-function theorem constructs the branch through a simple boundary
root. Local uniqueness at one nearby upper point and the identity theorem
then identify it with the original branch throughout an upper half-disc.
-/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace PolynomialWigner

/-- A simple boundary cluster root determines the analytic continuation of
the whole upper-half-plane branch near that boundary point. -/
theorem polynomial_branch_continuation_of_cluster (Q : ℂ[X][X])
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f {w : ℂ | 0 < w.im})
    (hRelation : ∀ w : ℂ, 0 < w.im → Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0)
    (E : ℝ) (a : ℂ) (w : ℕ → ℂ) (hUpper : ∀ n, 0 < (w n).im)
    (hw : Tendsto w atTop (𝓝 (E : ℂ))) (hfw : Tendsto (f ∘ w) atTop (𝓝 a))
    (hSimple : Q.derivative.eval₂ (Polynomial.evalRingHom (E : ℂ)) a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g E ∧ g E = a ∧
      ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → f z = g z := by
  have hPair : Tendsto (fun n => (w n, f (w n))) atTop (𝓝 ((E : ℂ), a)) :=
    hw.prodMk_nhds hfw
  have hRoot : Q.eval₂ (Polynomial.evalRingHom (E : ℂ)) a = 0 := by
    have hLim := ((bivariate_eval_contDiff Q).continuous.tendsto ((E : ℂ), a)).comp hPair
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hRelation (w n) (hUpper n)).symm))
  obtain ⟨g, hg, hgE, _, hUnique⟩ := exists_analytic_polynomial_branch Q E a hRoot hSimple
  obtain ⟨r, hr, hgBall⟩ := hg.exists_ball_analyticOnNhd
  have hLocal : ∀ᶠ p : ℂ × ℂ in 𝓝 ((E : ℂ), a), ∀ᶠ q : ℂ × ℂ in 𝓝 p,
      Q.eval₂ (Polynomial.evalRingHom q.1) q.2 = 0 → g q.1 = q.2 :=
    eventually_eventually_nhds.mpr hUnique
  have hBall : ∀ᶠ n in atTop, w n ∈ Metric.ball (E : ℂ) r :=
    hw.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨n, hnLocal, hnBall⟩ := ((hPair.eventually hLocal).and hBall).exists
  have hEqLocal : f =ᶠ[𝓝 (w n)] g := by
    have hP : Tendsto (fun z => (z, f z)) (𝓝 (w n)) (𝓝 (w n, f (w n))) :=
      tendsto_id.prodMk_nhds (hf (w n) (hUpper n)).continuousAt
    have hPos : ∀ᶠ z : ℂ in 𝓝 (w n), 0 < z.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hUpper n)
    filter_upwards [hP.eventually hnLocal, hPos] with z hz hzPos
    exact (hz (hRelation z hzPos)).symm
  let s : Set ℂ := Metric.ball (E : ℂ) r ∩ {z : ℂ | 0 < z.im}
  have hs : IsPreconnected s :=
    ((convex_ball (E : ℂ) r).inter ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have hFOn : AnalyticOnNhd ℂ f s := fun z hz => hf z hz.2
  have hEq : Set.EqOn f g s :=
    hFOn.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => hgBall z hz.1) hs ⟨hnBall, hUpper n⟩ hEqLocal
  refine ⟨g, hg, hgE, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (E : ℂ) hr] with z hz hzPos
  exact hEq ⟨hz, hzPos⟩

/-- A standard vertical sequence approaches a real boundary point from above. -/
def upperVerticalSequence (E : ℝ) (n : ℕ) : ℂ :=
  (E : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I

theorem upperVerticalSequence_upper (E : ℝ) (n : ℕ) : 0 < (upperVerticalSequence E n).im := by
  simp only [upperVerticalSequence, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, zero_mul, add_zero, zero_add]
  positivity

theorem upperVerticalSequence_tendsto (E : ℝ) :
    Tendsto (upperVerticalSequence E) atTop (𝓝 (E : ℂ)) := by
  have hη := Complex.continuous_ofReal.continuousAt.tendsto.comp
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [upperVerticalSequence, Complex.ofReal_zero, zero_mul, add_zero] using
    (tendsto_const_nhds.add (hη.mul_const Complex.I))

/-- Local boundedness gives a convergent upper vertical subsequence, without
assuming existence of a boundary limit. -/
theorem exists_upper_boundary_cluster_of_locally_bounded (f : ℂ → ℂ) (E : ℝ)
    (hBound : ∃ C : ℝ, ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → ‖f z‖ ≤ C) :
    ∃ a : ℂ, ∃ w : ℕ → ℂ, (∀ n, 0 < (w n).im) ∧
      Tendsto w atTop (𝓝 (E : ℂ)) ∧ Tendsto (f ∘ w) atTop (𝓝 a) := by
  obtain ⟨C, hC⟩ := hBound
  have hMem : ∀ᶠ n in atTop, f (upperVerticalSequence E n) ∈ Metric.closedBall (0 : ℂ) C := by
    filter_upwards [(upperVerticalSequence_tendsto E).eventually hC] with n hn
    simpa only [Metric.mem_closedBall, dist_zero_right] using hn (upperVerticalSequence_upper E n)
  obtain ⟨a, _, φ, hφ, hLim⟩ := (isCompact_closedBall (0 : ℂ) C).tendsto_subseq' hMem.frequently
  refine ⟨a, upperVerticalSequence E ∘ φ, fun n => upperVerticalSequence_upper E (φ n),
    (upperVerticalSequence_tendsto E).comp hφ.tendsto_atTop, ?_⟩
  exact hLim


/-- Two genuine polynomial relations exclude finitely many pole and branch
energies. The second relation is for the first relation's partial derivative
along the branch and has nonzero constant coefficient. -/
theorem algebraic_branch_continuation_off_finite_set_of_relations
    (Q R : ℂ[X][X]) (hQ : Q ≠ 0) (hR : R.coeff 0 ≠ 0)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f {w : ℂ | 0 < w.im})
    (hRelation : ∀ w : ℂ, 0 < w.im → Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0)
    (hDerivativeRelation : ∀ w : ℂ, 0 < w.im → R.eval₂ (Polynomial.evalRingHom w)
      (Q.derivative.eval₂ (Polynomial.evalRingHom w) (f w)) = 0) :
    ∃ exceptional : Set ℝ, exceptional.Finite ∧ ∀ E ∉ exceptional,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g E ∧
        ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → f z = g z := by
  let exceptional := algebraicPoleExceptional Q ∪ algebraicZeroExceptional R
  have hFin : exceptional.Finite := (algebraicPoleExceptional_finite Q hQ).union
    (algebraicZeroExceptional_finite_of_constant_nonzero R hR)
  refine ⟨exceptional, hFin, fun E hE => ?_⟩
  have hLead : Q.leadingCoeff.eval (E : ℂ) ≠ 0 := by
    intro hzero
    exact hE (Or.inl ⟨(E : ℂ), hzero, Complex.ofReal_re E⟩)
  have hConstant : (R.coeff 0).eval (E : ℂ) ≠ 0 := by
    intro hzero
    exact hE (Or.inr ⟨(E : ℂ), hzero, Complex.ofReal_re E⟩)
  obtain ⟨C, _, hBound⟩ := bivariate_roots_locally_bounded Q E hLead
  have hBoundF : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → ‖f z‖ ≤ C := by
    filter_upwards [hBound] with z hz hPos
    exact hz (f z) (hRelation z hPos)
  obtain ⟨a, w, hUpper, hw, hfw⟩ :=
    exists_upper_boundary_cluster_of_locally_bounded f E ⟨C, hBoundF⟩
  have hPair : Tendsto (fun n => (w n, f (w n))) atTop (𝓝 ((E : ℂ), a)) :=
    hw.prodMk_nhds hfw
  have hDerivLimit := ((bivariate_eval_contDiff Q.derivative).continuous.tendsto
    ((E : ℂ), a)).comp hPair
  have hRLimit := ((bivariate_eval_contDiff R).continuous.tendsto
    ((E : ℂ), Q.derivative.eval₂ (Polynomial.evalRingHom (E : ℂ)) a)).comp
      (hw.prodMk_nhds hDerivLimit)
  have hRAt : R.eval₂ (Polynomial.evalRingHom (E : ℂ))
      (Q.derivative.eval₂ (Polynomial.evalRingHom (E : ℂ)) a) = 0 :=
    tendsto_nhds_unique hRLimit (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (hDerivativeRelation (w n) (hUpper n)).symm))
  have hSimple : Q.derivative.eval₂ (Polynomial.evalRingHom (E : ℂ)) a ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.eval₂_at_zero] at hRAt
    exact hConstant hRAt
  obtain ⟨g, hg, _, hAgree⟩ := polynomial_branch_continuation_of_cluster Q f hf hRelation
    E a w hUpper hw hfw hSimple
  exact ⟨g, hg, hAgree⟩

end PolynomialWigner
