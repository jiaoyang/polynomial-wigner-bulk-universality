import PolynomialWigner.GermDysonAlgebraicity
import PolynomialWigner.AlgebraicRelations
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial equations for analytic Dyson entries

The algebraicity theorem supplies a nonzero bivariate polynomial. Equality
of its meromorphic germs is converted back to an actual equation throughout
a neighborhood, including the center by continuity.
-/

noncomputable section
open scoped Topology
open Filter Polynomial
namespace PolynomialWigner

@[simp] theorem MeromorphicGerm.coe_aeval_coordinate {z : ℂ} (p : ℂ[X]) :
    ((aeval (MeromorphicGerm.coordinate z) p : MeromorphicGerm z) : PuncturedGerm z) =
      Germ.ofFun (fun w => p.eval w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Polynomial.eval_add]
      change ((aeval (MeromorphicGerm.coordinate z) p : MeromorphicGerm z) : PuncturedGerm z) +
        ((aeval (MeromorphicGerm.coordinate z) q : MeromorphicGerm z) : PuncturedGerm z) = _
      rw [hp, hq]
      rfl
  | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      rfl

theorem MeromorphicGerm.coe_bivariate_eval {z : ℂ} (Q : ℂ[X][X])
    (f : ℂ → ℂ) (hf : MeromorphicAt f z) :
    ((Q.eval₂ (aeval (MeromorphicGerm.coordinate z)).toRingHom
      (MeromorphicGerm.ofFunction f hf) : MeromorphicGerm z) : PuncturedGerm z) =
        Germ.ofFun (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval₂_add]
      change ((p.eval₂ _ _ : MeromorphicGerm z) : PuncturedGerm z) +
        ((q.eval₂ _ _ : MeromorphicGerm z) : PuncturedGerm z) = _
      rw [hp, hq]
      rfl
  | monomial n p =>
      simp only [Polynomial.eval₂_monomial]
      change ((aeval (MeromorphicGerm.coordinate z) p : MeromorphicGerm z) : PuncturedGerm z) *
        (Germ.ofFun f) ^ n = _
      rw [MeromorphicGerm.coe_aeval_coordinate]
      rfl

/-- The evaluation of a bivariate polynomial along a continuous branch is continuous. -/
theorem continuousAt_bivariate_eval (Q : ℂ[X][X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) :
    ContinuousAt (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval₂_add] using hp.add hq
  | monomial n p =>
      simpa only [Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom] using
        p.continuous.continuousAt.mul (hf.pow n)

/-- A germ polynomial equation for a continuous representative holds on a
full neighborhood of the base point. -/
theorem MeromorphicGerm.bivariate_relation_eventually {z : ℂ} (Q : ℂ[X][X])
    (f : ℂ → ℂ) (hf : MeromorphicAt f z) (hc : ContinuousAt f z)
    (hQ : Q.eval₂ (aeval (MeromorphicGerm.coordinate z)).toRingHom
      (MeromorphicGerm.ofFunction f hf) = 0) :
    ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0 := by
  have h : ∀ᶠ w in 𝓝[≠] z, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0 := by
    apply Germ.coe_eq.mp
    simpa only [MeromorphicGerm.coe_bivariate_eval] using
      congrArg (fun a : MeromorphicGerm z => (a : PuncturedGerm z)) hQ
  have hz : Q.eval₂ (Polynomial.evalRingHom z) (f z) = 0 :=
    tendsto_nhds_unique ((continuousAt_bivariate_eval Q hc).mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm))
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with w hw
  by_cases hwz : w = z
  · simpa only [hwz] using hz
  · exact hw hwz


/-- A meromorphic germ represented continuously by a nonzero value is nonzero. -/
theorem MeromorphicGerm.ofFunction_ne_zero_of_value {z : ℂ} (f : ℂ → ℂ)
    (hf : MeromorphicAt f z) (hc : ContinuousAt f z) (hne : f z ≠ 0) :
    MeromorphicGerm.ofFunction f hf ≠ 0 := by
  intro hzero
  have h : ∀ᶠ w in 𝓝[≠] z, f w = 0 := by
    apply Germ.coe_eq.mp
    exact congrArg (fun a : MeromorphicGerm z => (a : PuncturedGerm z)) hzero
  apply hne
  exact tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h.mono fun _ hw => hw.symm))

/-- Nonzero algebraic analytic functions have an actual polynomial relation
whose constant coefficient is a nonzero polynomial in the coordinate. -/
theorem analytic_algebraic_nonzero_polynomial_relation {z : ℂ}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z)
    (halg : IsAlgebraic (spectralGermField z) (MeromorphicGerm.ofFunction f hf.meromorphicAt))
    (hne : f z ≠ 0) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0 := by
  obtain ⟨Q, hQ, hc, heq⟩ := exists_bivariate_relation_nonzero_constant
    (MeromorphicGerm.coordinate z) (MeromorphicGerm.ofFunction f hf.meromorphicAt) halg
    (MeromorphicGerm.ofFunction_ne_zero_of_value f hf.meromorphicAt hf.continuousAt hne)
  refine ⟨Q, hQ, ?_, MeromorphicGerm.bivariate_relation_eventually Q f
    hf.meromorphicAt hf.continuousAt heq⟩
  intro hz
  exact hc (by rw [hz]; exact map_zero _)

/-- Evaluation of a polynomial is analytic, proved directly from its finite sum. -/
theorem analyticAt_polynomial_eval (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w => p.eval w) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
      simpa only [Polynomial.eval_monomial] using
        (analyticAt_const.mul (analyticAt_id.pow n) : AnalyticAt ℂ (fun w : ℂ => c * w ^ n) z)

/-- Bivariate polynomial evaluation preserves analyticity. -/
theorem analyticAt_bivariate_eval (Q : ℂ[X][X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) z := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using hp.add hq
  | monomial n p =>
      simpa only [Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom] using
        (analyticAt_polynomial_eval p z).mul (hf.pow n)

/-- The identity theorem propagates the polynomial relation from one
neighborhood to the connected analytic domain. -/
theorem bivariate_relation_on_connected (Q : ℂ[X][X]) {f : ℂ → ℂ} {s : Set ℂ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hs : IsPreconnected s) (hz : z ∈ s)
    (heq : ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0) :
    ∀ w ∈ s, Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0 := by
  have hAnalytic : AnalyticOnNhd ℂ (fun w => Q.eval₂ (Polynomial.evalRingHom w) (f w)) s :=
    fun w hw => analyticAt_bivariate_eval Q (hf w hw)
  exact hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs hz heq

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Actual nonzero polynomial equations for every entry of an analytic stable
Dyson solution; the equation holds in a neighborhood, not just abstractly as a germ. -/
theorem analytic_dyson_entries_polynomial_relation {k d : ℕ} (L : Pencil k d) {z : ℂ}
    (M : ℂ → InternalMatrix d) (hM : AnalyticAt ℂ M z)
    (hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (M w)) * M w = 1)
    (hStable : Function.Injective (L.stability (M z) (M z))) (i j : Fin (d + 1)) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧
      Q.map (aeval (MeromorphicGerm.coordinate z)).toRingHom ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (M w i j) = 0 := by
  obtain ⟨Q, hQ, hmap, heq⟩ := exists_bivariate_relation_of_algebraic
    (MeromorphicGerm.coordinate z) (analyticMatrixGerm M hM i j)
    (analytic_dyson_entries_algebraic L M hM hDyson hStable i j)
  refine ⟨Q, hQ, hmap, ?_⟩
  exact MeromorphicGerm.bivariate_relation_eventually Q (fun w => M w i j)
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hM i) j).meromorphicAt
    (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hM i) j).continuousAt heq


/-- Holomorphy of the physical branch gives analyticity at every point in the
upper half-plane, by the complex differentiability theorem. -/
theorem UpperHolomorphic.analyticOnNhd {k d : ℕ} {L : Pencil k d} {D : DysonData L}
    (hHol : UpperHolomorphic D) : AnalyticOnNhd ℂ D.M {w : ℂ | 0 < w.im} := by
  have hd : DifferentiableOn ℂ D.M {w : ℂ | 0 < w.im} :=
    fun w hw => (hHol w hw).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)

/-- Stability at one upper-half-plane point supplies nonzero polynomial
relations for every entry on the entire upper half-plane. -/
theorem upper_dyson_entries_polynomial_relation {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (hHol : UpperHolomorphic D) {z : ℂ} (hz : 0 < z.im)
    (hStable : Function.Injective (L.stability (D.M z) (D.M z))) (i j : Fin (d + 1)) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ ∀ w : ℂ, 0 < w.im →
      Q.eval₂ (Polynomial.evalRingHom w) (D.M w i j) = 0 := by
  have hM := hHol.analyticOnNhd z hz
  have hDyson : ∀ᶠ w in 𝓝 z, (L.constant w - L.variance (D.M w)) * D.M w = 1 := by
    have hPos : ∀ᶠ w in 𝓝 z, 0 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
    filter_upwards [hPos] with w hw
    rw [← D.dyson w (ne_of_gt hw)]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w (ne_of_gt hw)))
  obtain ⟨Q, hQ, _, heq⟩ := analytic_dyson_entries_polynomial_relation L D.M hM hDyson hStable i j
  refine ⟨Q, hQ, ?_⟩
  apply bivariate_relation_on_connected Q _ _ hz heq
  · exact fun w hw => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hHol.analyticOnNhd w hw) i) j
  · exact ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected


/-- Any one regular energy supplies a stable point in the upper half-plane. -/
theorem conditionR_exists_upper_stable_point {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (hR : ConditionR D E) :
    ∃ z : ℂ, 0 < z.im ∧ Function.Injective (L.stability (D.M z) (D.M z)) := by
  obtain ⟨δ, C, hδ, _, h⟩ := hR
  let z : ℂ := (E : ℂ) + Complex.I
  have hz : 0 < z.im := by simp [z]
  have hNear : |z.re - E| < δ := by simpa [z] using hδ
  obtain ⟨Q, hleft, _, _⟩ := (h z hNear hz).2.2
  exact ⟨z, hz, Function.LeftInverse.injective hleft⟩

/-- One regular energy and holomorphy force algebraic polynomial relations
for all entries throughout the upper half-plane. -/
theorem conditionR_upper_entries_polynomial_relation {k d : ℕ} {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (i j : Fin (d + 1)) :
    ∃ Q : ℂ[X][X], Q ≠ 0 ∧ ∀ w : ℂ, 0 < w.im →
      Q.eval₂ (Polynomial.evalRingHom w) (D.M w i j) = 0 := by
  obtain ⟨z, hz, hStable⟩ := conditionR_exists_upper_stable_point D E hR
  exact upper_dyson_entries_polynomial_relation D hHol hz hStable i j

end PolynomialWigner
