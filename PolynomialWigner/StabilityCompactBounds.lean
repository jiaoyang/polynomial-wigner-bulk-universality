import PolynomialWigner.StabilityDeterminant
import Mathlib.Topology.Order.Compact

/-!
# Uniform stability on compact parameter sets

Injectivity at every point of a compact family yields a uniform inverse bound,
by minimizing the norm of the operator on the unit sphere. The bound is for
the actual stability map and the entrywise matrix norm used in Condition R.
-/

noncomputable section
open scoped Topology
open Set Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k d : ℕ}

/-- Compact injective families of pencil stability operators have uniformly
bounded two-sided inverses. -/
theorem uniform_stability_on_compact (L : Pencil k d)
    {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) (M : α → InternalMatrix d) (hM : ContinuousOn M s)
    (hinj : ∀ x ∈ s, Function.Injective (L.stability (M x) (M x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, StableWithBound (L.stability (M x) (M x)) C := by
  let U := s ×ˢ Metric.sphere (0 : InternalMatrix d) 1
  have hUc : IsCompact U := hs.prod (isCompact_sphere 0 1)
  have hF : ContinuousOn (fun p : α × InternalMatrix d =>
      ‖L.stability (M p.1) (M p.1) p.2‖) U := by
    have hMc : ContinuousOn (fun p : α × InternalMatrix d => M p.1) U :=
      hM.comp continuousOn_fst (fun _ hp => hp.1)
    have hS : ContinuousOn (fun p : α × InternalMatrix d => L.variance p.2) U :=
      L.varianceCLM.continuous.comp continuous_snd |>.continuousOn
    exact (continuousOn_snd.sub ((hMc.mul hS).mul hMc)).norm
  have hpos : ∀ p ∈ U, 0 < ‖L.stability (M p.1) (M p.1) p.2‖ := by
    intro p hp
    apply norm_pos_iff.mpr
    intro hz
    have hpzero : p.2 = 0 := hinj p.1 hp.1
      (by simpa [Pencil.stability, Pencil.variance] using hz)
    have hn : ‖p.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2
    simp [hpzero] at hn
  obtain ⟨m, hm, hmin⟩ := hUc.exists_forall_le' hF hpos
  refine ⟨m⁻¹, inv_pos.mpr hm, fun x hx => ?_⟩
  apply stableWithBound_of_lower_bound (L.stabilityLM (M x) (M x))
  intro R
  by_cases hR : R = 0
  · rw [hR, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _)
  have hn : 0 < ‖R‖ := norm_pos_iff.mpr hR
  let a : ℂ := (‖R‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖R‖⁻¹ := by simp [a]
  have hu : a • R ∈ Metric.sphere (0 : InternalMatrix d) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, ha, inv_mul_cancel₀ hn.ne']
  have hh := hmin (x, a • R) ⟨hx, hu⟩
  change m ≤ ‖L.stabilityLM (M x) (M x) (a • R)‖ at hh
  rw [map_smul, norm_smul, ha] at hh
  have hmul := mul_le_mul_of_nonneg_left hh hn.le
  rw [← mul_assoc ‖R‖, mul_inv_cancel₀ hn.ne', one_mul] at hmul
  calc
    ‖R‖ = m⁻¹ * (‖R‖ * m) := by field_simp
    _ ≤ m⁻¹ * ‖L.stabilityLM (M x) (M x) R‖ :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm.le)

/-- For an analytic Dyson family, the concrete nonzero stability determinant
supplies the injectivity input to compact uniform bounds. -/
theorem uniform_stability_on_compact_of_determinant (L : Pencil k d)
    {s : Set ℂ} (hs : IsCompact s) (M : ℂ → InternalMatrix d)
    (hM : ContinuousOn M s)
    (hdet : ∀ w ∈ s, L.stabilityDeterminant (M w) (M w) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ w ∈ s, StableWithBound (L.stability (M w) (M w)) C :=
  uniform_stability_on_compact L hs M hM (fun w hw =>
    L.stability_injective_of_determinant_ne_zero (M w) (M w) (hdet w hw))

/-- At an injective matrix value, stability inverses are uniformly bounded
throughout a neighborhood of that value. -/
theorem stability_bounded_near_matrix (L : Pencil k d) (M₀ : InternalMatrix d)
    (hinj : Function.Injective (L.stability M₀ M₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M in 𝓝 M₀, StableWithBound (L.stability M M) C := by
  have hc : Continuous (fun M : InternalMatrix d => L.stabilityDeterminant M M) := by
    change Continuous (fun M : InternalMatrix d => (fieldStabilityMatrix L.K M M).det)
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [fieldStabilityMatrix_apply]
    exact (continuous_apply i.2).comp ((continuous_apply i.1).comp
      (continuous_const.sub ((continuous_id.mul continuous_const).mul continuous_id)))
  have hopen : IsOpen {M : InternalMatrix d | L.stabilityDeterminant M M ≠ 0} :=
    isOpen_ne_fun hc continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen M₀
    (L.stabilityDeterminant_ne_zero M₀ M₀ hinj)
  have hhalf : 0 < r / 2 := by positivity
  have hi : ∀ M ∈ Metric.closedBall M₀ (r / 2),
      Function.Injective (L.stability M M) := by
    intro M hM
    apply L.stability_injective_of_determinant_ne_zero
    apply hball
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hM) (by linarith)
  obtain ⟨C, hC, hbound⟩ := uniform_stability_on_compact L
    (isCompact_closedBall M₀ (r / 2)) id continuousOn_id hi
  exact ⟨C, hC, Filter.mem_of_superset (Metric.closedBall_mem_nhds M₀ hhalf) hbound⟩

/-- Convergence to an injective limiting stability matrix supplies the required
uniform inverse bound at infinity; it need not be assumed separately. -/
theorem stability_bounded_of_tendsto (L : Pencil k d)
    {α : Type*} {l : Filter α} {M : α → InternalMatrix d} {M₀ : InternalMatrix d}
    (hM : Tendsto M l (𝓝 M₀)) (hinj : Function.Injective (L.stability M₀ M₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l, StableWithBound (L.stability (M x) (M x)) C := by
  obtain ⟨C, hC, hbound⟩ := stability_bounded_near_matrix L M₀ hinj
  exact ⟨C, hC, hM.eventually hbound⟩

/-- Increasing an inverse bound preserves the same two-sided inverse. -/
theorem StableWithBound.mono {B : InternalMatrix d → InternalMatrix d} {C D : ℝ}
    (h : StableWithBound B C) (hCD : C ≤ D) : StableWithBound B D := by
  obtain ⟨Q, hQB, hBQ, hQ⟩ := h
  exact ⟨Q, hQB, hBQ, fun R => (hQ R).trans
    (mul_le_mul_of_nonneg_right hCD (norm_nonneg R))⟩

/-- The inverse-matrix growth clause of Condition R follows from the Dyson
identity and the uniform matrix bound. Only the stability and matrix bounds
need be established in the regularity argument. -/
theorem conditionR_of_matrix_and_stability_bounds {L : Pencil k d} (D : DysonData L)
    (E δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hbound : ∀ z : ℂ, |z.re - E| < δ → 0 < z.im →
      ‖D.M z‖ ≤ C ∧ StableWithBound (L.stability (D.M z) (D.M z)) C) :
    ConditionR D E := by
  let C' := C + ‖L.K₀‖ + ‖distinguished d‖ + ‖L.varianceCLM‖ * C + 1
  have hCC' : C ≤ C' := by
    dsimp [C']
    linarith [norm_nonneg L.K₀, norm_nonneg (distinguished d),
      mul_nonneg (norm_nonneg L.varianceCLM) hC.le]
  refine ⟨δ, C', hδ, lt_of_lt_of_le hC hCC', fun z hz hi => ?_⟩
  obtain ⟨hMz, hStable⟩ := hbound z hz hi
  refine ⟨hMz.trans hCC', ?_, hStable.mono hCC'⟩
  rw [D.dyson z (ne_of_gt hi), Pencil.constant]
  calc
    ‖L.K₀ - z • distinguished d - L.variance (D.M z)‖ ≤
        ‖L.K₀‖ + ‖z‖ * ‖distinguished d‖ + ‖L.variance (D.M z)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add_right
        ((norm_sub_le _ _).trans (by rw [norm_smul])) _)
    _ ≤ ‖L.K₀‖ + ‖z‖ * ‖distinguished d‖ + ‖L.varianceCLM‖ * C := by
      apply add_le_add_left
      exact (L.varianceCLM.le_opNorm (D.M z)).trans
        (mul_le_mul_of_nonneg_left hMz (norm_nonneg _))
    _ ≤ C' * (1 + ‖z‖) := by
      have hK : 0 ≤ ‖L.K₀‖ := norm_nonneg _
      have hJ : 0 ≤ ‖distinguished d‖ := norm_nonneg _
      have hS : 0 ≤ ‖L.varianceCLM‖ * C := mul_nonneg (norm_nonneg _) hC.le
      have hzN : 0 ≤ ‖z‖ := norm_nonneg _
      dsimp [C']
      nlinarith

/-- A continuous family on a closed domain, with injective stability everywhere
and an injective limit at infinity, has global uniform matrix and stability bounds. -/
theorem uniform_bounds_of_cocompact_limit (L : Pencil k d)
    {s : Set ℂ} (hs : IsClosed s) (M : ℂ → InternalMatrix d)
    (hM : ContinuousOn M s)
    (hinj : ∀ z ∈ s, Function.Injective (L.stability (M z) (M z)))
    (Mlimit : InternalMatrix d)
    (hlim : Tendsto M (cocompact ℂ ⊓ 𝓟 s) (𝓝 Mlimit))
    (hinfty : Function.Injective (L.stability Mlimit Mlimit)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ s, ‖M z‖ ≤ C ∧ StableWithBound (L.stability (M z) (M z)) C := by
  obtain ⟨Ctail, hCtail, hstable⟩ := stability_bounded_of_tendsto L hlim hinfty
  have hnorm : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 s, ‖M z‖ ≤ ‖Mlimit‖ + 1 :=
    (hlim.norm.eventually (eventually_lt_nhds (lt_add_one ‖Mlimit‖))).mono (fun _ h => h.le)
  have hevent := eventually_inf_principal.mp (hnorm.and hstable)
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hevent
  have hKS : IsCompact (K ∩ s) := hK.inter_right hs
  have hMc := hM.mono (inter_subset_right : K ∩ s ⊆ s)
  obtain ⟨C₁, hC₁⟩ := hKS.exists_bound_of_continuousOn hMc
  obtain ⟨C₂, hC₂, hB₂⟩ := uniform_stability_on_compact L hKS M hMc
    (fun z hz => hinj z hz.2)
  let C := |C₁| + C₂ + Ctail + ‖Mlimit‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have h₁ : C₁ ≤ C := by dsimp [C]; linarith [le_abs_self C₁, norm_nonneg Mlimit]
  have h₂ : C₂ ≤ C := by dsimp [C]; linarith [abs_nonneg C₁, norm_nonneg Mlimit]
  have h₃ : Ctail ≤ C := by dsimp [C]; linarith [abs_nonneg C₁, norm_nonneg Mlimit]
  have h₄ : ‖Mlimit‖ + 1 ≤ C := by dsimp [C]; linarith [abs_nonneg C₁]
  refine ⟨C, hC, fun z hz => ?_⟩
  by_cases hzK : z ∈ K
  · exact ⟨(hC₁ z ⟨hzK, hz⟩).trans h₁, (hB₂ z ⟨hzK, hz⟩).mono h₂⟩
  · obtain ⟨hn, hb⟩ := hout hzK hz
    exact ⟨hn.trans h₄, hb.mono h₃⟩

/-- All heights in Condition R are handled by compactness plus the limiting
stability at infinity. Boundary continuation is expressed by a continuous
extension to the closed strip, agreeing with the physical branch above it. -/
theorem conditionR_of_closed_strip_extension {L : Pencil k d} (D : DysonData L)
    (E δ : ℝ) (hδ : 0 < δ) (M : ℂ → InternalMatrix d)
    (hM : ContinuousOn M {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im})
    (heq : ∀ z : ℂ, |z.re - E| < δ → 0 < z.im → M z = D.M z)
    (hdet : ∀ z : ℂ, |z.re - E| ≤ δ → 0 ≤ z.im →
      L.stabilityDeterminant (M z) (M z) ≠ 0)
    (Mlimit : InternalMatrix d)
    (hlim : Tendsto M (cocompact ℂ ⊓ 𝓟 {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im}) (𝓝 Mlimit))
    (hinfty : Function.Injective (L.stability Mlimit Mlimit)) : ConditionR D E := by
  have hs : IsClosed {z : ℂ | |z.re - E| ≤ δ ∧ 0 ≤ z.im} :=
    (isClosed_le ((Complex.continuous_re.sub continuous_const).abs) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨C, hC, hb⟩ := uniform_bounds_of_cocompact_limit L hs M hM
    (fun z hz => L.stability_injective_of_determinant_ne_zero (M z) (M z)
      (hdet z hz.1 hz.2)) Mlimit hlim hinfty
  apply conditionR_of_matrix_and_stability_bounds D E δ C hδ hC
  intro z hz hi
  simpa only [heq z hz hi] using hb z ⟨hz.le, hi.le⟩

end PolynomialWigner
