import PolynomialWigner.GermPolynomialRelations
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytic continuation through a simple algebraic root

The local analytic branch and its uniqueness are constructed with the inverse
function theorem. A nonzero polynomial partial derivative is the only
nondegeneracy hypothesis.
-/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace PolynomialWigner

/-- A scalar implicit-function theorem, including local uniqueness. -/
theorem exists_analytic_scalar_implicit (f : ℂ × ℂ → ℂ) (z a : ℂ)
    (df : (ℂ × ℂ) →L[ℂ] ℂ) (hSmooth : ContDiffAt ℂ 1 f (z, a))
    (hDeriv : HasFDerivAt f df (z, a)) (hSimple : df (0, 1) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = a ∧
      (∀ᶠ w in 𝓝 z, f (w, g w) = f (z, a)) ∧
      (∀ᶠ p in 𝓝 (z, a), f p = f (z, a) → g p.1 = p.2) := by
  let T : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, f p)
  let J : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod df
  have hJ : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u, v⟩ huv
    have hu : u = 0 := congrArg Prod.fst huv
    have hd0 : df (u, v) = 0 := congrArg Prod.snd huv
    have hd : df (0, v) = 0 := by simpa only [hu] using hd0
    have hscale : df (0, v) = v * df (0, 1) := by
      calc
        df (0, v) = df (v • (0, 1)) := by congr 1; ext <;> simp
        _ = v * df (0, 1) := df.map_smul v (0, 1)
    rw [hscale] at hd
    exact Prod.ext hu ((mul_eq_zero.mp hd).resolve_right hSimple)
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective J.toLinearMap ⟨hJ,
      (LinearMap.injective_iff_surjective).mp hJ⟩).toContinuousLinearEquiv
  have hTD : HasFDerivAt T (e : _ →L[ℂ] _) (z, a) :=
    (hasFDerivAt_fst (p := (z, a))).prodMk hDeriv
  have hTS : ContDiffAt ℂ 1 T (z, a) := contDiff_fst.contDiffAt.prodMk hSmooth
  have hStrict := hTS.hasStrictFDerivAt' hTD (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let G := hTS.localInverse hTD (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let g := fun w : ℂ => (G (w, f (z, a))).2
  have hG : G (z, f (z, a)) = (z, a) :=
    hTS.localInverse_apply_image hTD (by norm_num)
  have hGSmooth : ContDiffAt ℂ 1 G (z, f (z, a)) :=
    hTS.to_localInverse hTD (by norm_num)
  have hgSmooth : ContDiffAt ℂ 1 g z :=
    contDiff_snd.contDiffAt.comp z
      (hGSmooth.comp z (contDiff_id.prodMk contDiff_const).contDiffAt)
  have hgAnalytic : AnalyticAt ℂ g z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hgSmooth.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  refine ⟨g, hgAnalytic, congrArg Prod.snd hG, ?_, ?_⟩
  · have hRight : ∀ᶠ p in 𝓝 (z, f (z, a)), T (G p) = p := hStrict.eventually_right_inverse
    have hLift : Tendsto (fun w : ℂ => (w, f (z, a))) (𝓝 z) (𝓝 (z, f (z, a))) :=
      (continuous_id.prodMk continuous_const).tendsto z
    filter_upwards [hLift.eventually hRight] with w hw
    have hfst : (G (w, f (z, a))).1 = w := congrArg Prod.fst hw
    have hsnd := congrArg Prod.snd hw
    change f ((G (w, f (z, a))).1, g w) = f (z, a) at hsnd
    rwa [hfst] at hsnd
  · have hLeft : ∀ᶠ p in 𝓝 (z, a), G (T p) = p := hStrict.eventually_left_inverse
    filter_upwards [hLeft] with p hp hEq
    change (G (p.1, f (z, a))).2 = p.2
    have hP : T p = (p.1, f (z, a)) := by simp only [T, hEq]
    rw [← hP, hp]

/-- Polynomial evaluation in one scalar variable is smooth. -/
theorem polynomial_eval_contDiff (p : ℂ[X]) : ContDiff ℂ 1 (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
      simpa only [Polynomial.eval_monomial] using
        (contDiff_const.mul (contDiff_id.pow n) : ContDiff ℂ 1 (fun z : ℂ => c * z ^ n))

/-- A bivariate polynomial is smooth in both variables. -/
theorem bivariate_eval_contDiff (Q : ℂ[X][X]) :
    ContDiff ℂ 1 (fun p : ℂ × ℂ => Q.eval₂ (Polynomial.evalRingHom p.1) p.2) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using hp.add hq
  | monomial n p =>
      simpa only [Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom] using
        ((polynomial_eval_contDiff p).comp contDiff_fst).mul (contDiff_snd.pow n)

/-- A simple root of a bivariate polynomial admits a unique local analytic branch. -/
theorem exists_analytic_polynomial_branch (Q : ℂ[X][X]) (z a : ℂ)
    (hRoot : Q.eval₂ (Polynomial.evalRingHom z) a = 0)
    (hSimple : Q.derivative.eval₂ (Polynomial.evalRingHom z) a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = a ∧
      (∀ᶠ w in 𝓝 z, Q.eval₂ (Polynomial.evalRingHom w) (g w) = 0) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (z, a),
        Q.eval₂ (Polynomial.evalRingHom p.1) p.2 = 0 → g p.1 = p.2) := by
  let f := fun p : ℂ × ℂ => Q.eval₂ (Polynomial.evalRingHom p.1) p.2
  have hSmooth : ContDiffAt ℂ 1 f (z, a) := (bivariate_eval_contDiff Q).contDiffAt
  have hDeriv : HasFDerivAt f (fderiv ℂ f (z, a)) (z, a) :=
    (hSmooth.differentiableAt (by norm_num)).hasFDerivAt
  have hComp : HasDerivAt (fun y : ℂ => f (z, y)) (fderiv ℂ f (z, a) (0, 1)) a :=
    hDeriv.comp_hasDerivAt a ((hasDerivAt_const a z).prodMk (hasDerivAt_id a))
  have hPoly : HasDerivAt (fun y : ℂ => f (z, y))
      (Q.derivative.eval₂ (Polynomial.evalRingHom z) a) a := by
    simpa only [f, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map] using
      (Q.map (Polynomial.evalRingHom z)).hasDerivAt a
  have hPartial : fderiv ℂ f (z, a) (0, 1) ≠ 0 := by
    rw [hComp.unique hPoly]
    exact hSimple
  obtain ⟨g, hg, hgz, hEq, hUnique⟩ := exists_analytic_scalar_implicit f z a
    (fderiv ℂ f (z, a)) hSmooth hDeriv hPartial
  refine ⟨g, hg, hgz, ?_, ?_⟩
  · simpa only [f, hRoot] using hEq
  · simpa only [f, hRoot] using hUnique

/-- A continuous solution approaching a simple root agrees with the analytic
implicit branch on its original domain. -/
theorem polynomial_branch_continuation_of_continuous_germ (Q : ℂ[X][X])
    (f : ℂ → ℂ) (z : ℂ) (s : Set ℂ) (hf : ContinuousAt f z)
    (hRoot : Q.eval₂ (Polynomial.evalRingHom z) (f z) = 0)
    (hSimple : Q.derivative.eval₂ (Polynomial.evalRingHom z) (f z) ≠ 0)
    (hRelation : ∀ᶠ w in 𝓝 z, w ∈ s → Q.eval₂ (Polynomial.evalRingHom w) (f w) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = f z ∧
      ∀ᶠ w in 𝓝 z, w ∈ s → f w = g w := by
  obtain ⟨g, hg, hgz, _, hUnique⟩ := exists_analytic_polynomial_branch Q z (f z) hRoot hSimple
  refine ⟨g, hg, hgz, ?_⟩
  have hPair : Tendsto (fun w => (w, f w)) (𝓝 z) (𝓝 (z, f z)) := tendsto_id.prodMk_nhds hf
  filter_upwards [hPair.eventually hUnique, hRelation] with w hw hRel hws
  exact (hw (hRel hws)).symm

end PolynomialWigner
