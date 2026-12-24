import PolynomialWigner.OrdinaryEstimateAdapter
import PolynomialWigner.OrdinaryAveragedReference
import PolynomialWigner.SharpFiniteMinorEvents

/-! The ordinary events at both reference heights, with a common deterministic
bound, follow from sharp entrywise control and the optimal averaged strip law. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

 theorem OptimalAveragedStripLaw.mono_width
    (h : OptimalAveragedStripLaw W P D E δ) {δ' : ℝ} (hδ : δ' ≤ δ) :
    OptimalAveragedStripLaw W P D E δ' := by
  intro γ hγ hγone ε hε s hs
  filter_upwards [h γ hγ hγone ε hε s hs] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,hre,hrest⟩
  exact ⟨z,hre.trans hδ,hrest⟩

 theorem RegularRectangleControl.matrix_bound_signed (R : RegularRectangleControl D E)
    {z : ℂ} (hre : |z.re-E| ≤ R.width) (hη : 0 < |z.im|) (hu : |z.im| ≤ 1) :
    ‖D.M z‖ ≤ R.bound := by
  have hupper {w : ℂ} (hre : |w.re-E| ≤ R.width) (him : 0 < w.im) (hu : w.im ≤ 1) :
      ‖D.M w‖ ≤ R.bound := by
    have hw : w∈spectralRectangle (E-R.width) (E+R.width) w.im 1 :=
      ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,le_rfl,hu⟩
    exact (R.regular w.im 1 him le_rfl w hw).1
  by_cases hz : 0 < z.im
  · exact hupper hre hz (by simpa only [abs_of_pos hz] using hu)
  · have hz' : z.im < 0 := by
      have hh := abs_pos.mp hη
      rcases lt_or_gt_of_ne hh with hh|hh
      · exact hh
      · contradiction
    have hh := hupper (w:=star z) (by simpa using hre)
      (by simpa using neg_pos.mpr hz')
      (by simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using hu)
    simpa only [D.reflection,Matrix.norm_conjTranspose] using hh

 theorem referenceHeight_geometry (η : ℕ→ℝ) {a δ : ℝ} (ha : 0 < a) (haone : a<1) (hδ : 0 < δ)
    (heq : ∀ᶠN : ℕ in atTop,η N=(N:ℝ)^(-a)) :
    ∀ᶠN : ℕ in atTop,2*η N ≤ δ ∧ 2*η N ≤ 1 ∧
      (N:ℝ)^((1-a)/2-1) ≤ η N/2 := by
  have hlim : Tendsto η atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)).congr' (heq.mono (fun _ h=>h.symm))
  have hsmall := eventually_nat_rpow_negative_small (by linarith : -((1-a)/2)<0)
    2 (by norm_num : (0:ℝ)<1)
  filter_upwards [heq,hlim.eventually (eventually_le_nhds (show 0 < δ/2 by positivity)),
    hlim.eventually (eventually_le_nhds (show (0:ℝ)<1/2 by norm_num)),hsmall,
    eventually_ge_atTop 1] with N he hδN h1 hsmall hN
  refine ⟨by linarith,by linarith,?_⟩
  rw [he]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  calc
    (N:ℝ)^((1-a)/2-1) = (N:ℝ)^(-((1-a)/2))*(N:ℝ)^(-a) := by
      rw [←Real.rpow_add hn]
      congr 1
      ring
    _ ≤ (N:ℝ)^(-a)/2 := by
      have hh := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn.le (-a))
      nlinarith

 theorem ordinary_reference_events_of_sharp_and_averaged
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P) (E : ℝ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (δs δa : ℝ) (hδs : 0 < δs) (hδa : 0 < δa)
    (hsharp : SharpOrdinaryEntrywiseLaw W P D E δs)
    (havg : OptimalAveragedStripLaw W P D E δa) :
    ∃M : ℝ,0≤M ∧ ∀ρ : ℝ,0 < ρ→
      Nonempty (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ) ∧
      Nonempty (OrdinaryResolventEstimateEvent W P D E averagedReferenceHeight M ρ) := by
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  let δ := min δs (min δa R.width)
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min hδs (lt_min hδa R.width_pos)
  have hs : δ≤δs := min_le_left _ _
  have ha : δ≤δa := (min_le_right _ _).trans (min_le_left _ _)
  have hwidth : δ≤R.width := (min_le_right _ _).trans (min_le_right _ _)
  have hM : ∀z : ℂ,|z.re-E|≤ δ →0 < |z.im| →|z.im| ≤ 1 →‖D.M z‖≤R.bound :=
    fun _ hre him hu=>R.matrix_bound_signed (hre.trans hwidth) him hu
  have hm0 := R.bound_pos.le
  refine ⟨(d+1:ℝ)*(1+R.bound),by positivity,?_⟩
  intro ρ hρ
  constructor
  · apply ordinaryEstimateEvent_of_sharp_and_averaged W P D E δ hδ
      (hsharp.mono_width hs) (havg.mono_width ha) R.bound R.bound_pos.le hM
      mesoscopicTraceHeight mesoscopicTraceHeight_pos ((1-(2/3:ℝ))/2) (by norm_num) (by norm_num)
      _ ρ hρ
    apply referenceHeight_geometry mesoscopicTraceHeight (by norm_num : (0:ℝ)<2/3)
      (by norm_num) hδ
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact mesoscopicTraceHeight_eq hN
  · apply ordinaryEstimateEvent_of_sharp_and_averaged W P D E δ hδ
      (hsharp.mono_width hs) (havg.mono_width ha) R.bound R.bound_pos.le hM
      averagedReferenceHeight averagedReferenceHeight_pos ((1-(5/6:ℝ))/2) (by norm_num) (by norm_num)
      _ ρ hρ
    apply referenceHeight_geometry averagedReferenceHeight (by norm_num : (0:ℝ)<5/6)
      (by norm_num) hδ
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact averagedReferenceHeight_eq hN

end PolynomialWigner
