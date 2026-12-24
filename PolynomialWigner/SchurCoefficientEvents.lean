import PolynomialWigner.SchurCutoffGrowth
import PolynomialWigner.WignerInputEvent
import PolynomialWigner.CanonicalSchurBounds
import PolynomialWigner.MinorL2Compression

/-! One measurable original-input event controls the polynomial Schur
coefficients at every matrix size, hence also at every input compression. -/
noncomputable section
open scoped ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

theorem UniformSchurControl.mono {k d : ℕ} {P : Pencil k d}
    {R a v A V : ℝ} (h : UniformSchurControl P R a v)
    (ha : 0≤a) (hv : 0≤v) (haA : a≤A) (hvV : v≤V) :
    UniformSchurControl P R A V := by
  intro N hN X hX hbound
  obtain ⟨S,hD,hV⟩ := h N hN X hX hbound
  exact ⟨S,hD.mono ha haA,hV.mono hv hvV⟩

/-- All matrix sizes use the same input cutoff exponent. This includes the
minor sizes and costs no probability union over the removed row. -/
theorem uniformSchurControl_of_polynomial_cutoff {k d : ℕ} (P : Pencil k d)
    (a v : ℝ → ℝ) (ha : ∀R,0≤a R) (hv : ∀R,0≤v R)
    (hpa : CutoffPolynomialBound a) (hpv : CutoffPolynomialBound v)
    (hcontrol : ∀R,1≤R → UniformSchurControl P R (a R) (v R))
    {ε : ℝ} (hε : 0<ε) :
    ∃δ : ℝ,0<δ ∧ ∀ᶠ N : ℕ in atTop,
      UniformSchurControl P (((N+1:ℕ):ℝ)^δ)
        (((N+1:ℕ):ℝ)^ε) (((N+1:ℕ):ℝ)^ε) := by
  let f : Bool → ℝ → ℝ := fun b=>if b then a else v
  have hf : ∀b,CutoffPolynomialBound (f b) := by
    intro b
    cases b
    · exact hpv
    · exact hpa
  obtain ⟨δ,hδ,hsmall⟩ := CutoffPolynomialBound.finite_rpow_loss f hf hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hsmall] with N hN
  have hR : (1:ℝ)≤((N+1:ℕ):ℝ)^δ := Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hδ.le
  apply (hcontrol _ hR).mono (ha _) (hv _)
  · exact (le_abs_self _).trans (hN true)
  · exact (le_abs_self _).trans (hN false)

structure UniformSchurCoefficientEvent {k d : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    (P : Pencil k d) (ε : ℝ) where
  cutoffExponent : ℝ
  cutoffExponent_pos : 0<cutoffExponent
  good : ℕ → Set Ω
  measurable_good : ∀N,MeasurableSet (good N)
  tail : ∀D : ℝ,0<D → ∀ᶠ N : ℕ in atTop,
    μ (good N)ᶜ≤ENNReal.ofReal (((N+1:ℕ):ℝ)^(-D))
  input : ∀N,∀ω∈good N,∀r,
    L2ActionBound (W.X (N+1) r ω) (((N+1:ℕ):ℝ)^cutoffExponent)
  control : ∀N,∀ω∈good N,
    UniformSchurControl P (((N+1:ℕ):ℝ)^cutoffExponent)
      (((N+1:ℕ):ℝ)^ε) (((N+1:ℕ):ℝ)^ε)

namespace UniformSchurCoefficientEvent
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {W : WignerInput k β Ω μ} {P : Pencil k d} {ε : ℝ}

theorem full (O : UniformSchurCoefficientEvent W P ε) (N : ℕ) (ω : Ω)
    (hω : ω∈O.good N) :
    ∃ S : P.SchurRepresentation (fun r=>W.X (N+1) r ω),
      L2ActionBound S.D (((N+1:ℕ):ℝ)^ε) ∧ L2ActionBound S.V (((N+1:ℕ):ℝ)^ε) :=
  O.control N ω hω (N+1) (Nat.succ_pos _) _ (fun r=>W.hermitian (N+1) r ω) (O.input N ω hω)

/-- All input minors obey the same Schur-coefficient bound on the same event.
No independence or probability union over the minor index is needed. -/
theorem minor (O : UniformSchurCoefficientEvent W P ε) (N : ℕ) (hN : 0<N)
    (i : Fin (N+1)) (ω : Ω) (hω : ω∈O.good N) :
    ∃ S : P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i),
      L2ActionBound S.D (((N+1:ℕ):ℝ)^ε) ∧ L2ActionBound S.V (((N+1:ℕ):ℝ)^ε) := by
  apply O.control N ω hω N hN _
  · exact inputMinor_hermitian _ i (fun r=>W.hermitian (N+1) r ω)
  · intro r
    exact (O.input N ω hω r).physicalMinor i

end UniformSchurCoefficientEvent

namespace WignerInput
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem exists_uniformSchurCoefficientEvent (P : Pencil k d)
    (a v : ℝ → ℝ) (ha : ∀R,0≤a R) (hv : ∀R,0≤v R)
    (hpa : CutoffPolynomialBound a) (hpv : CutoffPolynomialBound v)
    (hcontrol : ∀R,1≤R → UniformSchurControl P R (a R) (v R))
    {ε : ℝ} (hε : 0<ε) : Nonempty (UniformSchurCoefficientEvent W P ε) := by
  classical
  obtain ⟨δ,hδ,hsmall⟩ := uniformSchurControl_of_polynomial_cutoff P a v ha hv hpa hpv hcontrol hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hsmall
  let good : ℕ → Set Ω := fun N=>if N₀≤N then W.inputL2Event δ (N+1) else ∅
  have hcut (N : ℕ) : inputL2Cutoff δ (N+1)=((N+1:ℕ):ℝ)^δ :=
    max_eq_right (Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hδ.le)
  have hmem (N : ℕ) (ω : Ω) (hω : ω∈good N) : N₀≤N ∧ ω∈W.inputL2Event δ (N+1) := by
    dsimp [good] at hω
    split_ifs at hω with hN
    · exact ⟨hN,hω⟩
    · exact False.elim hω
  refine ⟨{
    cutoffExponent := δ
    cutoffExponent_pos := hδ
    good := good
    measurable_good := ?_
    tail := ?_
    input := ?_
    control := ?_
  }⟩
  · intro N
    dsimp [good]
    split_ifs
    · exact W.measurableSet_inputL2Event δ (N+1)
    · exact MeasurableSet.empty
  · intro D hD
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (W.eventually_uniform_l2ActionBound_probability δ D hδ hD),eventually_ge_atTop N₀]
      with N htail hN
    have he : (good N)ᶜ={ω|∃r,¬L2ActionBound (W.X (N+1) r ω) (((N+1:ℕ):ℝ)^δ)} := by
      ext ω
      simp [good,hN,inputL2Event,hcut N]
    rw [he]
    exact htail
  · intro N ω hω r
    simpa only [hcut N] using (hmem N ω hω).2 r
  · intro N ω hω
    exact hN₀ N (hmem N ω hω).1

/-- The coefficient event for the actual minimal pencil, proved from the
original Wigner input and the constructed polynomial Schur representation. -/
theorem exists_minimal_uniformSchurCoefficientEvent {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hNil : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    {ε : ℝ} (hε : 0<ε) :
    Nonempty (UniformSchurCoefficientEvent W (polynomialMinimalPencil p hp b₀ hb hr hs B) ε) := by
  exact W.exists_uniformSchurCoefficientEvent _
    (polynomialBlockL2Constant (minimalSchurBackgroundPolynomial p b₀ hb hr B))
    (polynomialBlockL2Constant (minimalSchurLiftPolynomial p b₀ hb hr B))
    (polynomialBlockL2Constant_nonneg _) (polynomialBlockL2Constant_nonneg _)
    (polynomialBlockL2Constant_cutoffPolynomialBound _) (polynomialBlockL2Constant_cutoffPolynomialBound _)
    (fun R hR=>polynomialMinimalPencil_uniformSchurControl p hp b₀ hNil hb hr ho hs B R hR) hε

end WignerInput
end PolynomialWigner
