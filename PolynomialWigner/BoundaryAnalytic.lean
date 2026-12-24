import PolynomialWigner.BoundaryStability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The analytic and boundary-stability consequences of condition R

`DysonData` records algebraic identities only. It does not construct the free
physical branch or assert its holomorphy. The holomorphy input below is kept
explicit; the derivative equation and ensuing boundary limit are proved.
-/
noncomputable section
open scoped BigOperators Topology ComplexOrder
open Filter Set

namespace PolynomialWigner

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 800000

variable {k d : ℕ}

/-- The analytic input supplied by the physical resolvent construction in Lemma 2.2. -/
def UpperHolomorphic {L : Pencil k d} (D : DysonData L) : Prop :=
  ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ D.M z

/-- Matrix multiplication is differentiated entrywise, so this lemma uses the
same entrywise matrix norm as `ConditionR`, rather than changing that norm. -/
theorem hasDerivAt_matrix_mul {n : Type*} [Fintype n] [DecidableEq n]
    {F G : ℂ → Matrix n n ℂ} {F' G' : Matrix n n ℂ} {z : ℂ}
    (hF : HasDerivAt F F' z) (hG : HasDerivAt G G' z) :
    HasDerivAt (fun w => F w * G w) (F' * G z + F z * G') z := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hFij := fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) j
  have hGij := fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i) j
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib]
    using HasDerivAt.sum (fun a _ => (hFij i a).mul (hGij a j))

/-- Variance is a continuous complex-linear map on the fixed matrix space. -/
def Pencil.varianceCLM (L : Pencil k d) : InternalMatrix d →L[ℂ] InternalMatrix d :=
  LinearMap.toContinuousLinearMap (varianceMap L.K)

@[simp] theorem Pencil.varianceCLM_apply (L : Pencil k d) (R : InternalMatrix d) :
    L.varianceCLM R = L.variance R := rfl

/-- The same-sign derivative equation (2.18) follows by differentiating the
polynomial Dyson identity. No derivative of a totalized inverse is needed. -/
theorem dyson_derivative_equation {L : Pencil k d} (D : DysonData L) {z : ℂ}
    (hz : z.im ≠ 0) {M' : InternalMatrix d} (hM : HasDerivAt D.M M' z) :
    L.stability (D.M z) (D.M z) M' = D.M z * distinguished d * D.M z := by
  have hK : HasDerivAt L.constant (-distinguished d) z := by
    simpa only [Pencil.constant, one_smul, zero_sub] using
      (hasDerivAt_const z L.K₀).sub ((hasDerivAt_id z).smul_const (distinguished d))
  have hS : HasDerivAt (fun w => L.variance (D.M w)) (L.variance M') z :=
    (L.varianceCLM.hasFDerivAt.comp_hasDerivAt z hM)
  have hProduct := hasDerivAt_matrix_mul (hK.sub hS) hM
  have hEq : (fun w => (L.constant w - L.variance (D.M w)) * D.M w) =ᶠ[𝓝 z]
      (fun _ => 1) := by
    have hIm : ∀ᶠ w : ℂ in 𝓝 z, w.im ≠ 0 :=
      (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz
    filter_upwards [hIm] with w hw
    rw [← D.dyson w hw]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible w hw))
  have hZero : (-distinguished d - L.variance M') * D.M z +
      (L.constant z - L.variance (D.M z)) * M' = 0 :=
    hProduct.unique ((hasDerivAt_const z (1 : InternalMatrix d)).congr_of_eventuallyEq hEq)
  have hMul := congrArg (fun R => D.M z * R) hZero
  have hInv : D.M z * (L.constant z - L.variance (D.M z)) = 1 := by
    rw [← D.dyson z hz]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (D.invertible z hz))
  dsimp only at hMul
  rw [mul_add, ← mul_assoc _ (L.constant z - L.variance (D.M z)), hInv,
    one_mul, mul_zero] at hMul
  dsimp [Pencil.stability]
  apply sub_eq_zero.mp
  calc
    M' - D.M z * L.variance M' * D.M z - D.M z * distinguished d * D.M z =
      D.M z * ((-distinguished d - L.variance M') * D.M z) + M' := by noncomm_ring
    _ = 0 := hMul

/-- Sandwiching by the distinguished projection has exactly one summand. -/
theorem distinguished_sandwich_apply (A B : InternalMatrix d) (i j : Fin (d+1)) :
    (A * distinguished d * B) i j = A i 0 * B 0 j := by
  classical
  simp [Matrix.mul_apply, distinguished, ite_and]

/-- The rank-one derivative forcing is bounded in the entrywise norm. -/
theorem norm_distinguished_sandwich_le (A B : InternalMatrix d) :
    ‖A * distinguished d * B‖ ≤ ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mpr
  intro i j
  rw [distinguished_sandwich_apply, norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
    (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

/-- Bounded inverse stability is a lower bound for the forward map. -/
theorem StableWithBound.norm_le {B : InternalMatrix d → InternalMatrix d} {C : ℝ}
    (h : StableWithBound B C) (R : InternalMatrix d) : ‖R‖ ≤ C * ‖B R‖ := by
  obtain ⟨Q, hQB, _, hQ⟩ := h
  simpa only [hQB R] using hQ (B R)

/-- Quantitative derivative bound from condition R at one spectral parameter. -/
theorem dyson_derivative_norm_le {L : Pencil k d} (D : DysonData L) {z : ℂ}
    (hz : z.im ≠ 0) {M' : InternalMatrix d} (hM : HasDerivAt D.M M' z)
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ‖D.M z‖ ≤ C)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C) :
    ‖M'‖ ≤ C ^ 3 := by
  calc
    ‖M'‖ ≤ C * ‖L.stability (D.M z) (D.M z) M'‖ := hStable.norm_le M'
    _ = C * ‖D.M z * distinguished d * D.M z‖ := by rw [dyson_derivative_equation D hz hM]
    _ ≤ C * (‖D.M z‖ * ‖D.M z‖) :=
      mul_le_mul_of_nonneg_left (norm_distinguished_sandwich_le _ _) hC
    _ ≤ C * (C * C) := mul_le_mul_of_nonneg_left
      (mul_le_mul hNorm hNorm (norm_nonneg _) hC) hC
    _ = C ^ 3 := by ring

/-- The stability operator as an actual complex-linear map. -/
def Pencil.stabilityLM (L : Pencil k d) (A B : InternalMatrix d) :
    InternalMatrix d →ₗ[ℂ] InternalMatrix d where
  toFun := L.stability A B
  map_add' R T := by
    have hS : L.variance (R + T) = L.variance R + L.variance T :=
      (varianceMap L.K).map_add R T
    simp only [Pencil.stability, hS, mul_add, add_mul]
    abel
  map_smul' c R := by
    have hS : L.variance (c • R) = c • L.variance R := (varianceMap L.K).map_smul c R
    simp only [Pencil.stability, hS, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply]

@[simp] theorem Pencil.stabilityLM_apply (L : Pencil k d) (A B R : InternalMatrix d) :
    L.stabilityLM A B R = L.stability A B R := rfl

/-- In finite dimension a lower bound gives both invertibility and the same
bound for the inverse. This is the boundary passage used in Lemma 2.4. -/
theorem stableWithBound_of_lower_bound (B : InternalMatrix d →ₗ[ℂ] InternalMatrix d)
    (C : ℝ) (h : ∀ R, ‖R‖ ≤ C * ‖B R‖) : StableWithBound B C := by
  have hInj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro R hR
    have hn := h R
    rw [hR, norm_zero, mul_zero] at hn
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  let e := LinearEquiv.ofBijective B ⟨hInj, LinearMap.surjective_of_injective hInj⟩
  refine ⟨e.symm, e.symm_apply_apply, e.apply_symm_apply, ?_⟩
  intro R
  have he : B (e.symm R) = R := e.apply_symm_apply R
  simpa only [he] using h (e.symm R)

/-- Uniformly bounded stability inverses persist when the two matrix arguments
converge. The result does not assume convergence of the inverse operators. -/
theorem stability_at_limit (L : Pencil k d) {α : Type*} {l : Filter α} [NeBot l]
    {A B : α → InternalMatrix d} {A₀ B₀ : InternalMatrix d} {C : ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀))
    (hStable : ∀ᶠ t in l, StableWithBound (L.stability (A t) (B t)) C) :
    StableWithBound (L.stability A₀ B₀) C := by
  apply stableWithBound_of_lower_bound (L.stabilityLM A₀ B₀) C
  intro R
  have hlim : Tendsto (fun t => C * ‖L.stability (A t) (B t) R‖) l
      (𝓝 (C * ‖L.stability A₀ B₀ R‖)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      ((hA.mul tendsto_const_nhds).mul hB)).norm)
  apply ge_of_tendsto hlim
  filter_upwards [hStable] with t ht
  exact ht.norm_le R

/-- A convex upper strip, with the interval written in order form. -/
def upperStrip (E δ : ℝ) : Set ℂ :=
  {z | E - δ < z.re ∧ z.re < E + δ} ∩ {z | 0 < z.im}

/-- The strip used in R is convex as a subset of the underlying real plane. -/
theorem convex_upperStrip (E δ : ℝ) : Convex ℝ (upperStrip E δ) := by
  exact ((convex_Ioo (E - δ) (E + δ)).linear_preimage Complex.reLm).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)

/-- Condition R and holomorphy give a uniformly bounded derivative on an upper strip. -/
theorem conditionR_derivative_bound {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z ∈ upperStrip E δ, ‖deriv D.M z‖ ≤ C ^ 3 := by
  obtain ⟨δ, C, hδ, hC, h⟩ := hR
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro z hz
  have hr : |z.re - E| < δ := abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  obtain ⟨hNorm, _, hStable⟩ := h z hr hz.2
  exact dyson_derivative_norm_le D (ne_of_gt hz.2) (hHol z hz.2).hasDerivAt
    hC.le hNorm hStable

/-- The physical branch admits a continuous extension to the whole plane which
agrees with it on an upper strip. Only its local boundary values are used. -/
theorem conditionR_continuous_extension {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ F : ℂ → InternalMatrix d,
      Continuous F ∧ EqOn D.M F (upperStrip E δ) := by
  obtain ⟨δ, C, hδ, hC, hBound⟩ := conditionR_derivative_bound D E hR hHol
  have hLip : LipschitzOnWith ⟨C ^ 3, (pow_pos hC 3).le⟩ D.M (upperStrip E δ) := by
    apply (convex_upperStrip E δ).lipschitzOnWith_of_nnnorm_deriv_le
    · intro z hz
      exact hHol z hz.2
    · intro z hz
      exact hBound z hz
  obtain ⟨F, hF, hEq⟩ := hLip.extend_finite_dimension
  exact ⟨δ, hδ, F, hF.continuous, hEq⟩

/-- The continuous upper boundary value exists; it is not postulated as part of R. -/
theorem conditionR_boundary_limit {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ Mplus : InternalMatrix d,
      Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 Mplus) := by
  obtain ⟨δ, hδ, F, hF, hEq⟩ := conditionR_continuous_extension D E hR hHol
  refine ⟨F E, ?_⟩
  have hPath : Tendsto (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous (fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ((hF.tendsto E).comp hPath).congr'
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  symm
  apply hEq
  constructor
  · change E - δ < ((E : ℂ) + (η : ℂ) * Complex.I).re ∧
      ((E : ℂ) + (η : ℂ) * Complex.I).re < E + δ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    constructor <;> linarith
  · simpa using hη

/-- Same-sign stability survives at any upper boundary limit, with the original
bound from R. This supplies the upper-branch invertibility assertion of Lemma 2.4. -/
theorem conditionR_boundary_stable {L : Pencil k d} (D : DysonData L) (E : ℝ)
    (hR : ConditionR D E) {Mplus : InternalMatrix d}
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Mplus)) :
    ∃ C : ℝ, 0 < C ∧ StableWithBound (L.stability Mplus Mplus) C := by
  obtain ⟨δ, C, hδ, hC, h⟩ := hR
  refine ⟨C, hC, stability_at_limit L hLimit hLimit ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with η hη
  apply (h ((E : ℂ) + (η : ℂ) * Complex.I) ?_ ?_).2.2
  · simpa using hδ
  · simpa using hη

/-- Conjugation transfers same-sign stability to the reflected branch. -/
theorem stableWithBound_adjoint (L : Pencil k d) (M : InternalMatrix d) {C : ℝ}
    (hStable : StableWithBound (L.stability M M) C) :
    StableWithBound (L.stability M.conjTranspose M.conjTranspose) C := by
  apply stableWithBound_of_lower_bound (L.stabilityLM M.conjTranspose M.conjTranspose) C
  intro R
  have h := hStable.norm_le R.conjTranspose
  have hAdj : (L.stability M M R.conjTranspose).conjTranspose =
      L.stability M.conjTranspose M.conjTranspose R := by
    simp [Pencil.stability, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      L.variance_conjTranspose, mul_assoc]
  simpa only [Pencil.stabilityLM_apply, ← hAdj, Matrix.norm_conjTranspose] using h

/-- Reflection gives the lower limit from the upper limit, with the two limits
kept separate. -/
theorem dyson_lower_limit_of_upper {L : Pencil k d} (D : DysonData L) (E : ℝ)
    {Mplus : InternalMatrix d}
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Mplus)) :
    Tendsto (fun η : ℝ => D.M ((E : ℂ) - (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Mplus.conjTranspose) := by
  have hc : Continuous (fun R : InternalMatrix d => R.conjTranspose) :=
    continuous_id.matrix_conjTranspose
  have heq : (fun η : ℝ => D.M ((E : ℂ) - (η : ℂ) * Complex.I)) =
      (fun η : ℝ => (D.M ((E : ℂ) + (η : ℂ) * Complex.I)).conjTranspose) := by
    funext η
    have hz : (E : ℂ) - (η : ℂ) * Complex.I =
        star ((E : ℂ) + (η : ℂ) * Complex.I) := by simp [sub_eq_add_neg]
    rw [hz, D.reflection]
  rw [heq]
  exact (hc.tendsto Mplus).comp hLimit

/-- The polynomial Dyson identity survives at an upper boundary limit. -/
theorem dyson_boundary_identity_of_tendsto {L : Pencil k d} (D : DysonData L) (E : ℝ)
    {Mplus : InternalMatrix d}
    (hLimit : Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 Mplus)) : (L.constant E - L.variance Mplus) * Mplus = 1 := by
  let z := fun η : ℝ => (E : ℂ) + (η : ℂ) * Complex.I
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (E : ℂ)) := by
    have hc : Continuous z := continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)
    simpa only [z, Complex.ofReal_zero, zero_mul, add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hConst : Continuous L.constant := continuous_const.sub
    (continuous_id.smul continuous_const)
  have hp := (((hConst.tendsto E).comp hz).sub
    ((L.varianceCLM.continuous.tendsto Mplus).comp hLimit)).mul hLimit
  have he : (fun η : ℝ =>
      (L.constant (z η) - L.variance (D.M (z η))) * D.M (z η)) =ᶠ[𝓝[>] 0]
      (fun _ => 1) := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη
    have hzIm : (z η).im ≠ 0 := by simpa [z] using ne_of_gt hη
    rw [← D.dyson (z η) hzIm]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.invertible (z η) hzIm))
  exact tendsto_nhds_unique hp (tendsto_const_nhds.congr' he.symm)

/-- Boundary values and both same-sign stability operators, constructed from R
and the holomorphy of the physical branch. This packages the continuous-boundary
and invertibility parts of Lemma 2.4, without assuming those conclusions. -/
theorem conditionR_boundary_values_and_stability {L : Pencil k d} (D : DysonData L)
    (E : ℝ) (hR : ConditionR D E) (hHol : UpperHolomorphic D) :
    ∃ Mplus : InternalMatrix d, ∃ C : ℝ, 0 < C ∧
      Tendsto (fun η : ℝ => D.M ((E : ℂ) + (η : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 Mplus) ∧
      Tendsto (fun η : ℝ => D.M ((E : ℂ) - (η : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 Mplus.conjTranspose) ∧
      (L.constant E - L.variance Mplus) * Mplus = 1 ∧
      StableWithBound (L.stability Mplus Mplus) C ∧
      StableWithBound (L.stability Mplus.conjTranspose Mplus.conjTranspose) C := by
  obtain ⟨Mplus, hLimit⟩ := conditionR_boundary_limit D E hR hHol
  obtain ⟨C, hC, hStable⟩ := conditionR_boundary_stable D E hR hLimit
  exact ⟨Mplus, C, hC, hLimit, dyson_lower_limit_of_upper D E hLimit,
    dyson_boundary_identity_of_tendsto D E hLimit, hStable,
    stableWithBound_adjoint L Mplus hStable⟩

/-- Stability as a continuous linear operator, for operator-topology arguments. -/
def Pencil.stabilityCLM (L : Pencil k d) (A B : InternalMatrix d) :
    InternalMatrix d →L[ℂ] InternalMatrix d :=
  LinearMap.toContinuousLinearMap (L.stabilityLM A B)

@[simp] theorem Pencil.stabilityCLM_apply (L : Pencil k d) (A B R : InternalMatrix d) :
    L.stabilityCLM A B R = L.stability A B R := rfl

/-- Dependence of stability on both matrix arguments is continuous in operator norm. -/
theorem Pencil.continuous_stabilityCLM (L : Pencil k d) :
    Continuous (fun p : InternalMatrix d × InternalMatrix d => L.stabilityCLM p.1 p.2) := by
  apply continuous_clm_apply.mpr
  intro R
  change Continuous (fun p : InternalMatrix d × InternalMatrix d =>
    R - p.1 * L.variance R * p.2)
  exact continuous_const.sub ((continuous_fst.mul continuous_const).mul continuous_snd)

/-- Same-sign invertibility at one point persists near that point. This allows
stability to be transferred to the field of local analytic or meromorphic germs. -/
theorem stability_injective_near_of_continuous (L : Pencil k d)
    (M : ℂ → InternalMatrix d) {z : ℂ}
    (hM : ContinuousAt M z) (hInjective : Function.Injective (L.stability (M z) (M z))) :
    ∀ᶠ w in 𝓝 z, Function.Injective (L.stability (M w) (M w)) := by
  have hpair : Tendsto (fun w => (M w, M w)) (𝓝 z) (𝓝 (M z, M z)) :=
    hM.prodMk hM
  have hc := (L.continuous_stabilityCLM.tendsto (M z, M z)).comp hpair
  have hi : Function.Injective (L.stabilityCLM (M z) (M z)) := hInjective
  have hopen : IsOpen {B : InternalMatrix d →L[ℂ] InternalMatrix d |
      Function.Injective B} := ContinuousLinearMap.isOpen_injective
  have hmem : ∀ᶠ (B : InternalMatrix d →L[ℂ] InternalMatrix d) in
      𝓝 (L.stabilityCLM (M z) (M z)), Function.Injective B :=
    hopen.mem_nhds hi
  exact hc.eventually hmem


/-- Specialization to the physical Dyson branch. -/
theorem stability_injective_near {L : Pencil k d} (D : DysonData L) {z : ℂ}
    (hM : ContinuousAt D.M z) (hInjective : Function.Injective (L.stability (D.M z) (D.M z))) :
    ∀ᶠ w in 𝓝 z, Function.Injective (L.stability (D.M w) (D.M w)) :=
  stability_injective_near_of_continuous L D.M hM hInjective

end PolynomialWigner
