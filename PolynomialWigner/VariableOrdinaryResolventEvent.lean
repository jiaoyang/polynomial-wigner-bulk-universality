import PolynomialWigner.OrdinaryResolventEvent
import PolynomialWigner.WignerInputEvent

/-! Ordinary resolvent estimates separated from the input cutoff. The latter
is supplied by the actual Wigner operator-norm tail theorem. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

structure OrdinaryResolventEstimateEvent {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (η : ℕ → ℝ) (M ρ : ℝ) where
  good : ℕ → Set Ω
  measurable_good : ∀ N,MeasurableSet (good N)
  tail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (good N)ᶜ ≤ ENNReal.ofReal (((N:ℝ)^q)⁻¹)
  single : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤M
  offdiagonal : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,i≠j →
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤
      (N:ℝ)^ρ/(Real.sqrt N*Real.sqrt (η N))
  averaged : ∀ N,0<N → ∀ ω∈good N,∀ w:ℂ,‖w-(E:ℂ)‖<2*η N → η N/2≤|w.im| →
    ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w (fun r=>W.X N r ω))-D.M w‖≤
      (N:ℝ)^ρ/((N:ℝ)*|w.im|)

structure VariableOrdinaryResolventEvent {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P)
    (E : ℝ) (η : ℕ → ℝ) (R : ℕ → ℝ) (M ρ : ℝ) where
  good : ℕ → Set Ω
  measurable_good : ∀ N,MeasurableSet (good N)
  tail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (good N)ᶜ ≤ ENNReal.ofReal (((N:ℝ)^q)⁻¹)
  input : ∀ N,0<N → ∀ ω∈good N,∀ r,L2ActionBound (W.X N r ω) (R N)
  single : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤M
  offdiagonal : ∀ N,0<N → ∀ ω∈good N,∀ (s:Bool) i j,i≠j →
    ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖≤
      (N:ℝ)^ρ/(Real.sqrt N*Real.sqrt (η N))
  averaged : ∀ N,0<N → ∀ ω∈good N,∀ w:ℂ,‖w-(E:ℂ)‖<2*η N → η N/2≤|w.im| →
    ‖physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w (fun r=>W.X N r ω))-D.M w‖≤
      (N:ℝ)^ρ/((N:ℝ)*|w.im|)


namespace OrdinaryResolventEstimateEvent
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : WignerInput k β Ω μ}
    {P : Pencil k d} {D : DysonData P} {E M ρ : ℝ} {η : ℕ → ℝ}

/-- The input event is proved from Wigner independence and moments; only the
ordinary one-resolvent estimates remain in the supplied event. -/
def withInputCutoff (O : OrdinaryResolventEstimateEvent W P D E η M ρ)
    (δ : ℝ) (hδ : 0<δ) :
    VariableOrdinaryResolventEvent W P D E η (fun N=>(N:ℝ)^δ) M ρ where
  good N := O.good N ∩ W.inputL2Event δ N
  measurable_good N := (O.measurable_good N).inter (W.measurableSet_inputL2Event δ N)
  tail := by
    intro q
    filter_upwards [O.tail (q+1),W.inputL2Event_tail δ hδ (q+1),eventually_ge_atTop 2] with N ho hw hn
    rw [Set.compl_inter]
    apply (measure_union_le _ _).trans ((add_le_add ho hw).trans ?_)
    have hh := two_polynomial_tails_le hn (q:ℝ)
    have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    rw [show (q:ℝ)+1=((q+1:ℕ):ℝ) by simp] at hh
    simpa only [Real.rpow_neg hp.le,Real.rpow_natCast] using hh
  input N hN ω hω r := by
    have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
    simpa only [WignerInput.inputL2Cutoff,max_eq_right (Real.one_le_rpow hn1 hδ.le)] using hω.2 r
  single N hN ω hω := O.single N hN ω hω.1
  offdiagonal N hN ω hω := O.offdiagonal N hN ω hω.1
  averaged N hN ω hω := O.averaged N hN ω hω.1

end OrdinaryResolventEstimateEvent

end PolynomialWigner
