import PolynomialWigner.GenericDeterministicData
import PolynomialWigner.OrdinarySignedTraces

/-! The entire regular two-resolvent and signed-trace chain needs only
realization, holomorphy and polynomial inverse growth. No minimality is used. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1600000

theorem GenericDeterministicData.mesoscopic_inverse_growth {k d : ℕ}
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : GenericDeterministicData p hp P D) (E : ℝ) (η : ℕ → ℝ)
    (hη : ∀ N,0<η N) (hlo : ∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) :
    ∃ C : ℝ,0≤C ∧ ∃ r : ℕ,∀ N,0<N → ∀ z : EntryIndex k N → ℂ,∀ s : Bool,∀ u w,
      ‖((P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) u w‖≤
        C*((N:ℝ)*entryNormEnvelope z)^r := by
  have hsign (s : Bool) := A.uniform_inverse_growth (fun N=>schurSignedParameter E (η N) s)
    (fun N=>schurSignedParameter_im_ne E (η N) (hη N) s) 1 (by norm_num) 1
  have hgrowth (s : Bool) : UniformEntryBound k (fun N=>Fin (d+1)×Fin N) (fun N=>Fin (d+1)×Fin N)
      (fun N z=>(P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) := by
    apply hsign s
    intro N hN
    have hi := abs_im_signedSpectralPoint E (η N) (hη N).le (!s)
    rw [←schurSignedParameter_eq_signedSpectralPoint] at hi
    simpa only [hi,pow_one,one_mul] using (mesoscopic_weak_scale_and_inverse hN (hlo N hN)).2
  obtain ⟨C,hC,r,hr⟩ := uniformEntryBound_finite_family
    (fun (s:Bool) N (z : EntryIndex k N → ℂ)=>
      (P.evaluate (schurSignedParameter E (η N) s) (hermitianMatricesFromEntries z))⁻¹) hgrowth
  exact ⟨C,hC,r,fun N hN z s u w=>hr s N hN z u w⟩


theorem GenericDeterministicData.regularTraceSize_stochasticallyDominated_variable_cutoff {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : GenericDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M) (hSchur : PolynomialSchurControl P) :
    ∃c : ℝ,0<c ∧ ∀η : ℕ → ℝ,∀hη : ∀N,0<η N,
      (∀N,0<N → η N≤1) →
      (∀N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ)) →
      StochasticallyDominated μ
        (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P
          (fun r=>W.X N r ω))) (fun _=>1) := by
  obtain ⟨F⟩ := exists_canonicalMomentData P p A.realizes D E b hR A.holomorphic
  have hFη : 0<F.η₀ := F.nonneg.2.2.2.2.2.2.1
  have hC : 0≤F.leadingThreshold := F.leadingThreshold_nonneg
  let c := min (F.η₀/2) (1/(4*(F.leadingThreshold+1)))
  have hc : 0<c := lt_min (by positivity) (by positivity)
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO
  obtain ⟨b₁,hb₁,hB⟩ := exists_finite_l2_bound (regularCoordinateFamily b)
  obtain ⟨Crough,hCrough,r,hrough⟩ := A.mesoscopic_inverse_growth E η hη hlo
  apply F.stochasticallyDominated_variable_cutoff W p A.realizes η hη hηone
    (fun N hN=>(mesoscopic_weak_scale_and_inverse hN (hlo N hN)).1) _
    b₁ M hb₁ hM hSchur hB hO Crough r hCrough hrough
  filter_upwards [hsmall,eventually_ge_atTop 1] with N hs hN
  have hNpos : 0<N := by omega
  refine ⟨hlo N hNpos,hs.trans (min_le_right _ _),?_⟩
  have hh := hs.trans (min_le_left _ _)
  linarith


theorem GenericDeterministicData.regularTwoResolvent_uniform_variable_cutoff {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : GenericDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M)
    (hSchur : PolynomialSchurControl P) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℕ → ℝ,∀ hη : ∀ N,0<η N,
      (∀ N,0<N → η N≤1) →
      (∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEstimateEvent W P D E η M ρ)) →
      ∀ Ba Bb : ℕ → InternalMatrix d,
      (∀N,Matrix.trace (b.P*Ba N)=0) → (∀N,Matrix.trace (b.P*Bb N)=0) →
      (∀N,‖Ba N‖≤1) → (∀N,‖Bb N‖≤1) →
      ∀ s t : Bool,StochasticallyDominated μ
        (fun N ω=>‖Matrix.trace (Bb N*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
            (schurSignedParameter E (η N) t) (fun r=>W.X N r ω) (Ba N)))‖) (fun _=>1) := by
  obtain ⟨c,hc,hZ⟩ := A.regularTraceSize_stochasticallyDominated_variable_cutoff W E b hR M hM hSchur
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO Ba Bb hBa hBb hBan hBbn s t
  exact canonicalRegularFinFamily_uniform_stochasticallyDominated P b E η hη
    (fun N ω r=>W.X N r ω) Ba Bb hBa hBb hBan hBbn s t (hZ η hη hηone hlo hsmall hO)


theorem GenericDeterministicData.signed_regular_traces_of_ordinary_events {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : GenericDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (M : ℝ) (hM : 0≤M) (hSchur : PolynomialSchurControl P)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty
      (OrdinaryResolventEstimateEvent W P D E mesoscopicTraceHeight M ρ)) :
    ∀a c (st : Bool×Bool),StochasticallyDominated μ
      (fun N ω=>‖signedTwoTrace
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(2:ℝ)/3):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)
        (Matrix.kronecker (regularCoordinate b.P 0 a c) (1:Matrix (Fin N) (Fin N) ℂ)) st‖/(N:ℝ))
      (fun _=>1) := by
  obtain ⟨c₀,hc₀,hZ⟩ := A.regularTraceSize_stochasticallyDominated_variable_cutoff W E b hR M hM hSchur
  have hsmall : ∀ᶠ N in atTop,mesoscopicTraceHeight N≤c₀ :=
    mesoscopicTraceHeight_tendsto.eventually (eventually_le_nhds hc₀)
  have hh := hZ mesoscopicTraceHeight mesoscopicTraceHeight_pos
    (fun _ hN=>mesoscopicTraceHeight_le_one hN)
    (fun _ hN=>(mesoscopicTraceHeight_eq hN).ge) hsmall hO
  intro a c st
  apply hh.mono _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro ω
  rw [abs_of_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)),
    abs_of_nonneg (zero_le_one.trans (one_le_regularTraceSize _))]
  have he : (-(2:ℝ)/3)=-(2/3:ℝ) := by ring
  rw [he,←mesoscopicTraceHeight_eq hN]
  exact signedTwoTrace_le_canonical_energy P b E _ (mesoscopicTraceHeight_pos N) hN
    (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω) a c st


end PolynomialWigner
