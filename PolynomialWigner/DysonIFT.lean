import PolynomialWigner.BoundaryAnalytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Analytic continuation at a stable Dyson boundary point

The polynomial Dyson map is augmented by the spectral parameter. Its Jacobian
is invertible precisely by same-sign stability. The inverse function theorem
then produces a holomorphic local branch, without postulating an extension.
-/
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
variable {k d : ℕ}

/-- Matrix multiplication as a continuous bilinear map for the fixed entrywise norm. -/
def internalMatrixMulCLM (d : ℕ) :
    InternalMatrix d →L[ℂ] InternalMatrix d →L[ℂ] InternalMatrix d :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (InternalMatrix d)))

@[simp] theorem internalMatrixMulCLM_apply (A B : InternalMatrix d) :
    internalMatrixMulCLM d A B = A * B := rfl

/-- The augmented polynomial equation; the desired value is `(z, 1)`. -/
def Pencil.dysonPolynomial (L : Pencil k d) (p : ℂ × InternalMatrix d) :
    ℂ × InternalMatrix d := (p.1, (L.constant p.1 - L.variance p.2) * p.2)

/-- Derivative of the affine factor `K(z)-S[M]`. -/
def Pencil.dysonAffineDerivative (L : Pencil k d) :
    (ℂ × InternalMatrix d) →L[ℂ] InternalMatrix d :=
  -(ContinuousLinearMap.fst ℂ ℂ (InternalMatrix d)).smulRight (distinguished d) -
    L.varianceCLM.comp (ContinuousLinearMap.snd ℂ ℂ (InternalMatrix d))

@[simp] theorem Pencil.dysonAffineDerivative_apply (L : Pencil k d) (q : ℂ × InternalMatrix d) :
    L.dysonAffineDerivative q = -q.1 • distinguished d - L.variance q.2 := by
  simp [Pencil.dysonAffineDerivative, neg_smul]

/-- The full augmented Jacobian. -/
def Pencil.dysonJacobian (L : Pencil k d) (p : ℂ × InternalMatrix d) :
    (ℂ × InternalMatrix d) →L[ℂ] (ℂ × InternalMatrix d) :=
  (ContinuousLinearMap.fst ℂ ℂ (InternalMatrix d)).prod
    ((internalMatrixMulCLM d).precompR (ℂ × InternalMatrix d)
      (L.constant p.1 - L.variance p.2) (ContinuousLinearMap.snd ℂ ℂ (InternalMatrix d)) +
    (internalMatrixMulCLM d).precompL (ℂ × InternalMatrix d) L.dysonAffineDerivative p.2)

@[simp] theorem Pencil.dysonJacobian_apply (L : Pencil k d) (p q : ℂ × InternalMatrix d) :
    L.dysonJacobian p q = (q.1,
      (L.constant p.1 - L.variance p.2) * q.2 +
        (-q.1 • distinguished d - L.variance q.2) * p.2) := by
  simp [Pencil.dysonJacobian, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, neg_smul, sub_mul, neg_mul, smul_mul_assoc]

/-- The augmented Dyson map is polynomial, hence smooth. -/
theorem Pencil.dysonPolynomial_contDiff (L : Pencil k d) :
    ContDiff ℂ 1 L.dysonPolynomial := by
  apply contDiff_fst.prodMk
  apply (internalMatrixMulCLM d).isBoundedBilinearMap.contDiff.comp₂
  · exact (contDiff_const.sub (contDiff_fst.smul contDiff_const)).sub
      (L.varianceCLM.contDiff.comp contDiff_snd)
  · exact contDiff_snd

/-- Fréchet differentiation of the actual polynomial Dyson map. -/
theorem Pencil.hasFDerivAt_dysonPolynomial (L : Pencil k d) (p : ℂ × InternalMatrix d) :
    HasFDerivAt L.dysonPolynomial (L.dysonJacobian p) p := by
  have hA : HasFDerivAt (fun q : ℂ × InternalMatrix d =>
      L.constant q.1 - L.variance q.2) L.dysonAffineDerivative p := by
    simpa only [Pencil.constant, Pencil.dysonAffineDerivative, zero_sub,
      Function.comp_def, Pencil.varianceCLM_apply] using
      ((hasFDerivAt_const L.K₀ p).sub
        ((hasFDerivAt_fst (p := p)).smul_const (distinguished d))).sub
        (L.varianceCLM.hasFDerivAt.comp p (hasFDerivAt_snd (p := p)))
  exact (hasFDerivAt_fst (p := p)).prodMk ((internalMatrixMulCLM d).hasFDerivAt_of_bilinear
    hA (hasFDerivAt_snd (p := p)))

/-- The invertibility needed for IFT follows from actual same-sign stability;
it is not a separate nondegeneracy assumption. -/
theorem Pencil.dysonJacobian_injective (L : Pencil k d) (z : ℂ) (M : InternalMatrix d)
    (hDyson : (L.constant z - L.variance M) * M = 1) {C : ℝ}
    (hStable : StableWithBound (L.stability M M) C) :
    Function.Injective (L.dysonJacobian (z, M)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨w, R⟩ h
  change L.dysonJacobian (z, M) (w, R) = 0 at h
  rw [Pencil.dysonJacobian_apply] at h
  have hw : w = 0 := congrArg Prod.fst h
  have hR : (L.constant z - L.variance M) * R + (-w • distinguished d - L.variance R) * M = 0 :=
    by simpa only [Pencil.dysonJacobian_apply] using congrArg Prod.snd h
  simp only [hw, neg_zero, zero_smul, zero_sub, neg_mul] at hR
  have hLeft : M * (L.constant z - L.variance M) = 1 := Matrix.mul_eq_one_comm.mp hDyson
  have hStab : L.stability M M R = 0 := by
    have hMult := congrArg (fun A => M * A) hR
    dsimp only at hMult
    rw [mul_add, ← mul_assoc M (L.constant z - L.variance M), hLeft,
      one_mul, mul_zero] at hMult
    simpa only [Pencil.stability, mul_neg, sub_eq_add_neg, mul_assoc] using hMult
  have hNorm := hStable.norm_le R
  rw [hStab, norm_zero, mul_zero] at hNorm
  have hRzero : R = 0 := norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))
  exact Prod.ext hw hRzero

/-- The augmented Jacobian as a continuous linear equivalence. -/
def Pencil.dysonJacobianEquiv (L : Pencil k d) (z : ℂ) (M : InternalMatrix d)
    (hDyson : (L.constant z - L.variance M) * M = 1) {C : ℝ}
    (hStable : StableWithBound (L.stability M M) C) :
    (ℂ × InternalMatrix d) ≃L[ℂ] (ℂ × InternalMatrix d) :=
  (LinearEquiv.ofBijective (L.dysonJacobian (z, M)).toLinearMap
    ⟨L.dysonJacobian_injective z M hDyson hStable,
      LinearMap.surjective_of_injective (L.dysonJacobian_injective z M hDyson hStable)⟩).toContinuousLinearEquiv

/-- The analytic implicit-function conclusion for a stable finite-dimensional
Dyson solution. The last clause is local uniqueness and identifies the new
analytic solution with any continuous physical branch approaching the point. -/
theorem exists_analytic_dyson_branch (L : Pencil k d) (z : ℂ) (M : InternalMatrix d)
    (hDyson : (L.constant z - L.variance M) * M = 1) {C : ℝ}
    (hStable : StableWithBound (L.stability M M) C) :
    ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F z ∧ F z = M ∧
      (∀ᶠ w in 𝓝 z, (L.constant w - L.variance (F w)) * F w = 1) ∧
      (∀ᶠ p : ℂ × InternalMatrix d in 𝓝 (z, M),
        (L.constant p.1 - L.variance p.2) * p.2 = 1 → F p.1 = p.2) := by
  let e := L.dysonJacobianEquiv z M hDyson hStable
  have hDeriv : HasFDerivAt L.dysonPolynomial (e : _ →L[ℂ] _) (z, M) :=
    L.hasFDerivAt_dysonPolynomial (z, M)
  have hSmooth : ContDiffAt ℂ 1 L.dysonPolynomial (z, M) :=
    L.dysonPolynomial_contDiff.contDiffAt
  have hStrict := hSmooth.hasStrictFDerivAt' hDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let G := hSmooth.localInverse hDeriv (by norm_num : (1 : WithTop ℕ∞) ≤ 1)
  let F := fun w : ℂ => (G (w, (1 : InternalMatrix d))).2
  have hValue : L.dysonPolynomial (z, M) = (z, 1) := by
    simp only [Pencil.dysonPolynomial, hDyson]
  have hG : G (z, 1) = (z, M) := by
    rw [← hValue]
    exact hSmooth.localInverse_apply_image hDeriv (by norm_num)
  have hGSmooth : ContDiffAt ℂ 1 G (z, 1) := by
    rw [← hValue]
    exact hSmooth.to_localInverse hDeriv (by norm_num)
  have hFSmooth : ContDiffAt ℂ 1 F z :=
    contDiff_snd.contDiffAt.comp z
      (hGSmooth.comp z (contDiff_id.prodMk contDiff_const).contDiffAt)
  have hAnalytic : AnalyticAt ℂ F z := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hFSmooth.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  refine ⟨F, hAnalytic, congrArg Prod.snd hG, ?_, ?_⟩
  · have hRight : ∀ᶠ p in 𝓝 (z, (1 : InternalMatrix d)), L.dysonPolynomial (G p) = p := by
      rw [← hValue]
      exact hStrict.eventually_right_inverse
    have hLift : Tendsto (fun w : ℂ => (w, (1 : InternalMatrix d))) (𝓝 z) (𝓝 (z, 1)) :=
      (continuous_id.prodMk continuous_const).tendsto z
    filter_upwards [hLift.eventually hRight] with w hw
    have hfst : (G (w, 1)).1 = w := congrArg Prod.fst hw
    have hsnd := congrArg Prod.snd hw
    change (L.constant (G (w, 1)).1 - L.variance (F w)) * F w = 1 at hsnd
    rwa [hfst] at hsnd
  · have hLeft : ∀ᶠ p in 𝓝 (z, M), G (L.dysonPolynomial p) = p :=
      hStrict.eventually_left_inverse
    filter_upwards [hLeft] with p hp
    intro hEq
    change (G (p.1, 1)).2 = p.2
    have hP : L.dysonPolynomial p = (p.1, 1) := by
      simp only [Pencil.dysonPolynomial, hEq]
    rw [← hP, hp]

/-- Local uniqueness identifies the IFT branch with any continuous Dyson
solution on any subset of the off-real domain. -/
theorem analytic_dyson_continuation_of_continuous_germ
    (L : Pencil k d) (D : DysonData L) (z : ℂ) (G : ℂ → InternalMatrix d)
    (hG : ContinuousAt G z) (s : Set ℂ) (hs : ∀ w ∈ s, w.im ≠ 0)
    (hAgree : ∀ᶠ w in 𝓝 z, w ∈ s → D.M w = G w)
    (hDyson : (L.constant z - L.variance (G z)) * G z = 1) {C : ℝ}
    (hStable : StableWithBound (L.stability (G z) (G z)) C) :
    ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F z ∧ F z = G z ∧
      (∀ᶠ w in 𝓝 z, w ∈ s → D.M w = F w) := by
  obtain ⟨F, hF, hFz, _, hUnique⟩ := exists_analytic_dyson_branch L z (G z) hDyson hStable
  refine ⟨F, hF, hFz, ?_⟩
  have hPair : Tendsto (fun w => (w, G w)) (𝓝 z) (𝓝 (z, G z)) :=
    tendsto_id.prodMk_nhds hG
  filter_upwards [hPair.eventually hUnique, hAgree] with w hw hEq
  intro hws
  have hD : (L.constant w - L.variance (G w)) * G w = 1 := by
    rw [← hEq hws, ← D.dyson w (hs w hws)]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w (hs w hws)))
  exact (hEq hws).trans (hw hD).symm

/-- A continuous extension on an upper strip agrees with the physical branch
on the upper half of a full neighborhood of the boundary energy. -/
theorem upperStrip_eventual_agreement {L : Pencil k d} (D : DysonData L) (E δ : ℝ)
    (hδ : 0 < δ) (G : ℂ → InternalMatrix d) (hEq : EqOn D.M G (upperStrip E δ)) :
    ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = G z := by
  have hRe : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), E - δ < z.re ∧ z.re < E + δ := by
    apply (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
    constructor <;> simpa using hδ
  filter_upwards [hRe] with z hz
  intro hIm
  exact hEq ⟨hz, hIm⟩

/-- A continuous extension near the upper half-plane fixes the vertical boundary
limit. This identifies the boundary value used by the inverse function theorem. -/
theorem upper_limit_of_continuous_germ {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (G : ℂ → InternalMatrix d) (hG : ContinuousAt G E)
    (hAgree : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = G z) :
    Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (G E)) := by
  let path := fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I
  have hPath : Tendsto path (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous path := by fun_prop
    simpa [path] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply (hG.tendsto.comp hPath).congr'
  filter_upwards [hPath.eventually hAgree, eventually_mem_nhdsWithin] with η hη hpos
  exact (hη (by simpa [path] using hpos)).symm

/-- Full upper-branch analytic continuation in Lemma 2.4: the extension agrees
with the physical branch throughout an upper neighborhood, not only on a line. -/
theorem conditionR_upper_analytic_continuation {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ F : ℂ → InternalMatrix d, AnalyticAt ℂ F E ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = F z) ∧
      (L.constant E - L.variance (F E)) * F E = 1 ∧
      ∃ C : ℝ, 0 < C ∧ StableWithBound (L.stability (F E) (F E)) C := by
  obtain ⟨δ, hδ, G, hG, hEq⟩ := conditionR_continuous_extension D E hR hHol
  have hAgree := upperStrip_eventual_agreement D E δ hδ G hEq
  have hLimit := upper_limit_of_continuous_germ D E G (hG.continuousAt) hAgree
  have hDyson := dyson_boundary_identity_of_tendsto D E hLimit
  obtain ⟨C, hC, hStable⟩ := conditionR_boundary_stable D E hR hLimit
  obtain ⟨F, hF, hFE, hAgreeF⟩ := analytic_dyson_continuation_of_continuous_germ L D E G
    hG.continuousAt {z | 0 < z.im} (fun z hz => ne_of_gt hz) hAgree hDyson hStable
  refine ⟨F, hF, hAgreeF, ?_, C, hC, ?_⟩ <;> rwa [hFE]

/-- Both analytic continuations in Lemma 2.4, separately constructed. Their
boundary values are adjoints, while the continuations need not coincide. -/
theorem conditionR_analytic_continuations {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ Fplus Fminus : ℂ → InternalMatrix d,
      AnalyticAt ℂ Fplus E ∧ AnalyticAt ℂ Fminus E ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = Fplus z) ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), z.im < 0 → D.M z = Fminus z) ∧
      Fminus E = (Fplus E).conjTranspose ∧
      (L.constant E - L.variance (Fplus E)) * Fplus E = 1 ∧
      (L.constant E - L.variance (Fminus E)) * Fminus E = 1 ∧
      ∃ C : ℝ, 0 < C ∧ StableWithBound (L.stability (Fplus E) (Fplus E)) C ∧
        StableWithBound (L.stability (Fminus E) (Fminus E)) C := by
  obtain ⟨Fplus, hPlus, hUpper, hDyson, C, hC, hStable⟩ :=
    conditionR_upper_analytic_continuation D E hR hHol
  let G := fun z : ℂ => (Fplus (star z)).conjTranspose
  have hStar : Tendsto (star : ℂ → ℂ) (𝓝 (E : ℂ)) (𝓝 (E : ℂ)) := by
    simpa using (continuous_star.tendsto (E : ℂ))
  have hG : ContinuousAt G E := by
    have hc : Continuous (fun R : InternalMatrix d => R.conjTranspose) :=
      continuous_id.matrix_conjTranspose
    simpa only [G, ContinuousAt, Complex.star_def, Complex.conj_ofReal, Function.comp_def] using
      (hc.tendsto (Fplus E)).comp (hPlus.continuousAt.tendsto.comp hStar)
  have hGE : G E = (Fplus E).conjTranspose := by simp [G]
  have hLower : ∀ᶠ z : ℂ in 𝓝 (E : ℂ), z.im < 0 → D.M z = G z := by
    filter_upwards [hStar.eventually hUpper] with z hz
    intro hIm
    have hRef := D.reflection (star z)
    simp only [star_star] at hRef
    rw [hRef, hz (by simpa using neg_pos.mpr hIm)]
  have hDysonLower : (L.constant E - L.variance (G E)) * G E = 1 := by
    have ht := congrArg Matrix.conjTranspose hDyson
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (L.constant_hermitian E).eq, L.variance_conjTranspose] at ht
    rw [hGE]
    exact Matrix.mul_eq_one_comm.mp ht
  have hStableLower : StableWithBound (L.stability (G E) (G E)) C := by
    rw [hGE]
    exact stableWithBound_adjoint L (Fplus E) hStable
  obtain ⟨Fminus, hMinus, hMinusE, hAgreeMinus⟩ :=
    analytic_dyson_continuation_of_continuous_germ L D E G hG {z | z.im < 0}
      (fun z hz => ne_of_lt hz) hLower hDysonLower hStableLower
  refine ⟨Fplus, Fminus, hPlus, hMinus, hUpper, hAgreeMinus,
    hMinusE.trans hGE, hDyson, ?_, C, hC, hStable, ?_⟩ <;> rwa [hMinusE]

/-- Lemma 2.4 in the article's boundary-data notation. Its analytic continuation,
same-sign invertibility, and both density fixed-point identities are all proved.
Holomorphy is the explicit physical-branch input from Lemma 2.2. -/
theorem boundary_analyticity_and_density_direction {L : Pencil k d}
    (D : DysonData L) (E : ℝ) (b : BoundaryData d)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 b.plus)) :
    (∃ Fplus Fminus : ℂ → InternalMatrix d,
      AnalyticAt ℂ Fplus E ∧ AnalyticAt ℂ Fminus E ∧
      Fplus E = b.plus ∧ Fminus E = b.minus ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), 0 < z.im → D.M z = Fplus z) ∧
      (∀ᶠ z : ℂ in 𝓝 (E : ℂ), z.im < 0 → D.M z = Fminus z)) ∧
    (∃ C : ℝ, 0 < C ∧ StableWithBound (L.stability b.plus b.plus) C ∧
      StableWithBound (L.stability b.minus b.minus) C) ∧
    b.P = b.plus * L.variance b.P * b.minus ∧
    b.P = b.minus * L.variance b.P * b.plus := by
  obtain ⟨Fplus, Fminus, hPlus, hMinus, hUpper, hLower, hAdj, _, _, C, hC,
    hStablePlus, hStableMinus⟩ := conditionR_analytic_continuations D E hR hHol
  have hFplus : Fplus E = b.plus := tendsto_nhds_unique
    (upper_limit_of_continuous_germ D E Fplus hPlus.continuousAt hUpper) hLimit
  have hFminus : Fminus E = b.minus := by rw [hAdj, hFplus, b.plus_adjoint]
  have hDensity := boundary_density_fixed L E b (boundaryDyson_of_tendsto L D E b hLimit)
  refine ⟨⟨Fplus, Fminus, hPlus, hMinus, hFplus, hFminus, hUpper, hLower⟩,
    ⟨C, hC, ?_, ?_⟩, hDensity⟩
  · simpa only [hFplus] using hStablePlus
  · simpa only [hFminus] using hStableMinus

end PolynomialWigner
