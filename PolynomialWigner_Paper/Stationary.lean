import PolynomialWigner_Paper.Shift

noncomputable section
open scoped Topology ENNReal CompactlySupported BoundedContinuousFunction
open MeasureTheory Filter BourgadeHuang BourgadeHuang.RationalBulk
namespace PolynomialWigner.Paper45.Intensity
set_option maxHeartbeats 1600000
variable (q : ℚ) (hq : 0 < q)

abbrev law (q : ℚ) (hq : 0 < q) : Measure LocalCountingMeasure := sineBetaLaw q hq
abbrev anchored (q : ℚ) (hq : 0 < q) : Measure AnchoredCountingState := sineBetaAnchoredLaw q hq

def translated (t : ℝ) (N : ℕ) (ω : GaussianBetaSpace) :=
  finiteAnchoredState (fun i => t+ω N i) 0

theorem shiftConvergence (t : ℝ) :
    VagueLawConverges (gaussianBetaProduct (q:ℝ) (by exact_mod_cast hq))
      (fun N ω => (translated t N ω).val.1) (law q hq) := by
  have hm (N) : Measurable (fun ω : GaussianBetaSpace => fun i => t+ω N i) :=
    measurable_pi_lambda _ (fun i => measurable_const.add
      ((measurable_pi_apply i).comp (measurable_pi_apply N)))
  apply characterization q hq _ (translated t)
    (fun N => (measurable_finiteAnchoredState _ _).comp (hm N))
  · intro N m
    exact integrable_microscopicResolvent_norm_pow (fun i => (measurable_pi_apply i).comp (hm N))
      0 (by simp) m
  intro n w hw v hv
  have hw' : (w-t).im ≠ 0 := by simpa using hw
  have hv' (j) : (v j-t).im ≠ 0 := by simpa using hv j
  simp only [translated,translatedLoop _ _ _ hw hv]
  exact gaussianBeta_vanishingHierarchy (q:ℝ) (by exact_mod_cast hq) n _ hw'
    (fun j => v j-t) hv'

theorem stationary (t : ℝ) : (law q hq).map (shift t) = law q hq := by
  have hm := (continuousShift t).measurable
  let ν : FiniteMeasure LocalCountingMeasure := ⟨(law q hq).map (shift t),inferInstance⟩
  let ρ : FiniteMeasure LocalCountingMeasure := ⟨law q hq,inferInstance⟩
  suffices h : ν=ρ from congrArg (fun m : FiniteMeasure LocalCountingMeasure =>
    (m : Measure LocalCountingMeasure)) h
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro F
  change (∫ ξ, F ξ ∂(law q hq).map (shift t)) = ∫ ξ, F ξ ∂law q hq
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  have h := gaussianBeta_vague_full_convergence q hq
    (F.compContinuous ⟨shift t,continuousShift t⟩)
  apply tendsto_nhds_unique h
  have he := shiftConvergence q hq t F
  apply he.congr'
  filter_upwards [] with N
  apply integral_congr_ae
  filter_upwards [] with ω
  exact congrArg F (shiftFinite t (ω N)).symm

#print axioms stationary
end PolynomialWigner.Paper45.Intensity
