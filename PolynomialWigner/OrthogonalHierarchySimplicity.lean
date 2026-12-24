import PolynomialWigner.MixedLoopCollision
import PolynomialWigner.AnchoredCubicBounds
import PolynomialWigner.SimplicityFromCubicMoments

/-! Simplicity of every orthogonal hierarchy law. The genuine first mixed
loop detects the nonnegative integer multiplicity polynomial m(m-1)(m+2);
all limit exchanges use proved anchor envelopes. -/
noncomputable section
open scoped Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1600000

lemma tendsto_integrated_mixedLoopCollision (s : AnchoredCountingState)
    (hs : anchoredLinearCoefficient s=0) (f : ℝ →C_c ℝ) :
    Tendsto (fun n:ℕ=>atomRecoveryHeight n^2*(∫x,f x*mixedLoopCollision s
      ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))) atTop
      (𝓝 ((Real.pi/2)*cubicMultiplicityExcess s.val.1 f)) := by
  have h := (((tendsto_integrated_anchored_cubic s hs f).add
    (tendsto_integrated_anchored_derivative_pair s hs f)).sub
    (tendsto_integrated_linear_recovery s f)).add
    ((tendsto_integrated_interaction_recovery s f).const_mul 2)
  convert h using 1
  · ext n
    exact integrated_mixedLoopCollision_split s f (atomRecoveryHeight_pos n)
  · unfold cubicMultiplicityExcess
    ring

lemma exists_integrated_mixedLoopCollision_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s:AnchoredCountingState,anchoredLinearCoefficient s=0 → ∀n:ℕ,
      ‖atomRecoveryHeight n^2*(∫x,f x*mixedLoopCollision s
        ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))‖≤C*(1+‖s.val.2‖)^3 := by
  obtain ⟨C3,hC3,h3⟩ := exists_integrated_anchored_cubic_anchor_bound f
  obtain ⟨C2,hC2,h2⟩ := exists_integrated_anchored_pair_anchor_bound f
  obtain ⟨C1,hC1,h1⟩ := exists_integrated_linear_anchor_bound f
  obtain ⟨CI,hCI,hI⟩ := exists_integrated_interaction_anchor_bound f
  refine ⟨C3+C2+C1+2*CI,by positivity,?_⟩
  intro s hs n
  let y := atomRecoveryHeight n
  let H := 1+‖s.val.2‖
  have hH : 1≤H := by dsimp [H]; linarith [norm_nonneg s.val.2]
  have hN : ‖s.val.2‖≤H := by dsimp [H]; linarith
  have hp3 : ‖s.val.2‖^3≤H^3 := pow_le_pow_left₀ (norm_nonneg _) hN 3
  have hp2 : ‖s.val.2‖^2≤H^3 := (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans
    (pow_le_pow_right₀ hH (by omega))
  have hp1 : ‖s.val.2‖≤H^3 := hN.trans (by simpa using pow_le_pow_right₀ hH (by omega : 1≤3))
  rw [integrated_mixedLoopCollision_split s f (atomRecoveryHeight_pos n)]
  have hb3 := (h3 s hs y (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).trans
    (mul_le_mul_of_nonneg_left hp3 hC3)
  have hb2 := (h2 s hs y (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)).trans
    (mul_le_mul_of_nonneg_left hp2 hC2)
  have hb1 := (h1 s n).trans (mul_le_mul_of_nonneg_left hp1 hC1)
  have hbI := (hI s n).trans (mul_le_mul_of_nonneg_left hp1 hCI)
  calc
    _ ≤ ((C3*H^3)+(C2*H^3))+(C1*H^3)+2*(CI*H^3) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · apply (norm_sub_le _ _).trans
        exact add_le_add ((norm_add_le _ _).trans (add_le_add hb3 hb2)) hb1
      · rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
        exact mul_le_mul_of_nonneg_left hbI (by norm_num)
    _ = _ := by dsimp [H]; ring

/-- The exact orthogonal mixed loop has zero expected cubic multiplicity
excess for every compact test. This is a dominated-convergence theorem, not a
formal interchange of the limit and expectation. -/
theorem orthogonal_integrable_cubicMultiplicityExcess_integral_zero
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s:AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (f : ℝ →C_c ℝ) :
    Integrable (fun s:AnchoredCountingState=>cubicMultiplicityExcess s.val.1 f) ν ∧
      (∫s,cubicMultiplicityExcess s.val.1 f ∂ν)=0 := by
  let F : ℕ → AnchoredCountingState → ℝ := fun n s=>atomRecoveryHeight n^2*
    (∫x,f x*mixedLoopCollision s ((x:ℂ)+(atomRecoveryHeight n:ℂ)*Complex.I))
  let g : AnchoredCountingState → ℝ := fun s=>(Real.pi/2)*cubicMultiplicityExcess s.val.1 f
  have hi (n:ℕ) : Integrable (F n) ν ∧ (∫s,F n s ∂ν)=0 :=
    expected_integrated_mixedLoopCollision_zero ν hh ha he f
      (atomRecoveryHeight_pos n) (atomRecoveryHeight_le_one n)
  have hzero := orthogonal_anchoredLinearCoefficient_eq_zero_ae ν hh ha he
  have hlim : ∀ᵐs∂ν,Tendsto (fun n=>F n s) atTop (𝓝 (g s)) :=
    hzero.mono (fun s hs=>tendsto_integrated_mixedLoopCollision s hs f)
  obtain ⟨C,hC,hb⟩ := exists_integrated_mixedLoopCollision_anchor_bound f
  have hdom : Integrable (fun s:AnchoredCountingState=>C*(1+‖s.val.2‖)^3) ν := by
    simpa only [zero_mul,Real.exp_zero,mul_one] using integrable_anchor_polynomial_exp ν ha he hC 3 0
  have hbound (n:ℕ) : ∀ᵐs∂ν,‖F n s‖≤C*(1+‖s.val.2‖)^3 := hzero.mono (fun s hs=>hb s hs n)
  have hmeas : AEStronglyMeasurable g ν :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n=>(hi n).1.aestronglyMeasurable) hlim
  have hgi : Integrable g ν := hdom.mono' hmeas (by
    filter_upwards [hzero,hlim] with s hs hl
    exact le_of_tendsto hl.norm (Eventually.of_forall (fun n=>hb s hs n)))
  have ht := tendsto_integral_of_dominated_convergence
    (μ:=ν) (F:=F) (f:=g) (fun s=>C*(1+‖s.val.2‖)^3)
    (fun n=>(hi n).1.aestronglyMeasurable) hdom hbound hlim
  have he0 : (∫s,g s ∂ν)=0 := tendsto_nhds_unique ht (by
    simpa only [(hi _).2] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0)))
  have hp : (Real.pi/2:ℝ)≠0 := ne_of_gt (by positivity)
  have hci : Integrable (fun s:AnchoredCountingState=>cubicMultiplicityExcess s.val.1 f) ν := by
    convert hgi.const_mul (Real.pi/2)⁻¹ using 1
    ext s
    dsimp [g]
    rw [←mul_assoc,inv_mul_cancel₀ hp,one_mul]
  refine ⟨hci,?_⟩
  dsimp [g] at he0
  rw [integral_const_mul] at he0
  exact (mul_eq_zero.mp he0).resolve_left hp

/-- Every probability law satisfying the actual orthogonal hierarchy and its
anchor exponential moment is supported on simple configurations. -/
theorem orthogonal_ae_simple_of_exactHierarchy
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .one) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s:AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν) :
    ∀ᵐs∂ν,∀x:ℝ,s.val.1.measure {x}≤1 := by
  apply ae_simple_of_compact_cubic_excess ν
  · intro f _
    exact (orthogonal_integrable_cubicMultiplicityExcess_integral_zero ν hh ha he f).1
  · intro f _
    exact (orthogonal_integrable_cubicMultiplicityExcess_integral_zero ν hh ha he f).2

end PolynomialWigner
