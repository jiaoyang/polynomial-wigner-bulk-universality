import PolynomialWigner.DysonBootstrap
import Mathlib.Topology.Order.IntermediateValue

/-! The deterministic continuity step of a local-law bootstrap. A continuous
error cannot cross the forbidden interval of a quadratic stability inequality.
The initial smallness and quantitative source bounds remain explicit. -/
noncomputable section
open scoped BigOperators
open Set
namespace PolynomialWigner

/-- A quadratic inequality propagates its small branch on a connected set.
This supplies the continuity step, rather than assuming smallness everywhere. -/
theorem quadratic_bootstrap_on_preconnected
    {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    (f : T → ℝ) (hf : ContinuousOn f s) (hfnonneg : ∀ t ∈ s, 0 ≤ f t)
    (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hbr : b*r ≤ 1/2) (har : 2*a < r)
    (hineq : ∀ t ∈ s, f t ≤ a+b*(f t)^2)
    {t₀ : T} (ht₀ : t₀ ∈ s) (hinitial : f t₀ < r) :
    ∀ t ∈ s, f t ≤ 2*a := by
  have hsmall : ∀ t ∈ s, f t < r := by
    intro t ht
    by_contra h
    have hcross := hs.intermediate_value ht₀ ht hf
      (show r ∈ Icc (f t₀) (f t) from ⟨hinitial.le,le_of_not_gt h⟩)
    obtain ⟨u,hu,heu⟩ := hcross
    have hi := hineq u hu
    rw [heu] at hi
    have hbmul := mul_le_mul_of_nonneg_right hbr hr.le
    nlinarith
  intro t ht
  have hi := hineq t ht
  have hbsmall : b*f t ≤ 1/2 := (mul_le_mul_of_nonneg_left (hsmall t ht).le hb).trans hbr
  have hbmul := mul_le_mul_of_nonneg_right hbsmall (hfnonneg t ht)
  nlinarith

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- Dependence of the actual evaluated pencil on the spectral parameter. -/
theorem Pencil.continuous_evaluate_spectral (L : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) : Continuous (fun z : ℂ => L.evaluate z X) := by
  apply continuous_matrix
  intro a b
  change Continuous (fun z : ℂ =>
    (L.K₀ a.1 b.1-z*distinguished d a.1 b.1)*(if a.2=b.2 then 1 else 0)-
      ∑ r, L.K r a.1 b.1*X r a.2 b.2)
  fun_prop

/-- Off the real axis, the actual generalized resolvent is continuous without
assuming continuity as additional probabilistic input. -/
theorem Pencil.continuousAt_physicalResolvent_spectral (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (z : ℂ) (hz : z.im ≠ 0) :
    ContinuousAt (fun w : ℂ => L.physicalResolvent w X) z := by
  have hdet := (hL N X z hX hz).1
  have hi : ContinuousAt Inv.inv (L.evaluate z X) := continuousAt_matrix_inv _ (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet)
  have hG := hi.comp (f := fun w : ℂ => L.evaluate w X) (x := z) (L.continuous_evaluate_spectral X).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro a
  apply continuousAt_pi.mpr
  intro b
  exact (continuousAt_pi.mp (continuousAt_pi.mp hG (a,i)) (b,j))

/-- The actual averaged resolvent is continuous at every nonreal parameter. -/
theorem Pencil.continuousAt_resolventMean_spectral (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r) (z : ℂ) (hz : z.im ≠ 0) :
    ContinuousAt (fun w : ℂ => L.resolventMean w X) z := by
  change ContinuousAt (fun w => (N : ℂ)⁻¹ • ∑ i, L.physicalResolvent w X i i) z
  apply ContinuousAt.const_smul
  apply tendsto_finset_sum
  intro i _
  exact continuousAt_pi.mp (continuousAt_pi.mp
    (L.continuousAt_physicalResolvent_spectral hL X hX z hz) i) i

/-- The actual averaged Dyson error remains on the small branch along a
connected spectral set once one point and the genuine residual are controlled. -/
theorem Pencil.actual_resolventMean_continuation (L : Pencil k d)
    {p : NCPolynomial k} (hL : L.Realizes p) (D : DysonData L)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀ r, (X r).conjTranspose = X r)
    (s : Set ℂ) (hs : IsPreconnected s) (hoff : ∀ z ∈ s, z.im ≠ 0)
    (hMcont : ContinuousOn D.M s)
    (C m ε r : ℝ) (hC : 0 ≤ C) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hr : 0 < r)
    (hM : ∀ z ∈ s, ‖D.M z‖ ≤ m)
    (hStable : ∀ z ∈ s, StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hsource : ∀ z ∈ s,
      ‖(((N+1 : ℕ) : ℂ)⁻¹) • ∑ i,
        L.schurDysonError z X i * L.physicalResolvent z X i i‖ ≤ ε)
    (hradius : (C*(d+1 : ℝ)^2*m*‖L.varianceCLM‖)*r ≤ 1/2)
    (hsmall : 2*(C*(d+1 : ℝ)*m*ε) < r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ s) (hinitial : ‖L.resolventMean z₀ X-D.M z₀‖ < r) :
    ∀ z ∈ s, ‖L.resolventMean z X-D.M z‖ ≤ 2*C*(d+1 : ℝ)*m*ε := by
  have hg : ContinuousOn (fun z => L.resolventMean z X) s := by
    intro z hz
    exact (L.continuousAt_resolventMean_spectral hL X hX z (hoff z hz)).continuousWithinAt
  have hineq (z : ℂ) (hz : z ∈ s) :
      ‖L.resolventMean z X-D.M z‖ ≤ C*(d+1 : ℝ)*m*ε+
        (C*(d+1 : ℝ)^2*m*‖L.varianceCLM‖)*‖L.resolventMean z X-D.M z‖^2 := by
    have hDyson : D.M z*(L.constant z-L.variance (D.M z))=1 := by
      rw [← D.dyson z (hoff z hz)]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z (hoff z hz)))
    apply (L.approximate_dyson_norm_bound _ _ _ _ hDyson
      (L.actual_averaged_approximate_dyson hL z (hoff z hz) X hX) C hC (hStable z hz)).trans
    apply add_le_add
    · gcongr
      · exact hM z hz
      · exact hsource z hz
    · gcongr
      exact hM z hz
  have h := quadratic_bootstrap_on_preconnected hs
    (fun z => ‖L.resolventMean z X-D.M z‖) ((hg.sub hMcont).norm)
    (fun z _ => norm_nonneg _) (C*(d+1 : ℝ)*m*ε)
    (C*(d+1 : ℝ)^2*m*‖L.varianceCLM‖) r (by positivity) (by positivity)
    hr hradius hsmall hineq hz₀ hinitial
  simpa only [mul_assoc] using h

end PolynomialWigner
