import PolynomialWigner.UniformFirstJetGrowth
import PolynomialWigner.IntegratedActualChannels

/-! The actual second-cumulant channel after exceptional-event removal. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem continuous_actualSecondCumulantTuple {d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) :
    Continuous (W.actualSecondCumulantTuple (N := N) P p hP T l m φ) := by
  apply continuous_finset_sum
  intro v _
  apply (continuous_const.mul _).mul
  · exact continuous_actualHighMomentJet P p hP T l m v.1 (if v.2 then (0,1) else (1,0))
  · exact P.continuous_hermitianTwoResolventJet p hP T.zs T.zt T.hs T.ht v.1 _ _ (0,0)

/-- The expectation of the actual coordinate sum is the exact derivative
channel occurring in the cumulant identity. -/
theorem integral_actualSecondCumulantTuple [IsProbabilityMeasure μ] {d N : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ)
    (hrough : ∀ S ∈ T::l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹)) :
    (∫ ω, W.actualSecondCumulantTuple P p hP T l m φ (W.entryTuple N ω) ∂μ) =
      ∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v *
        ∫ ω, actualCoefficientDerivative P p hP T φ (0,0) (W.entryTuple N ω) v *
          actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω) ∂μ := by
  have hi (v : EntryIndex k N × Bool) : Integrable (fun ω =>
      actualCoefficientDerivative P p hP T φ (0,0) (W.entryTuple N ω) v *
        actualHighMomentDerivative P p hP T l m v (W.entryTuple N ω)) μ :=
    integrable_actualCoefficientTestProduct μ P p hP T l (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hrough
      m v.1 _ _ (0,0) (if v.2 then (0,1) else (1,0))
  unfold actualSecondCumulantTuple
  simp_rw [mul_assoc]
  rw [integral_finset_sum _ (fun v _ => (hi v).const_mul _)]
  exact Finset.sum_congr rfl (fun v _ => integral_const_mul _ _)

/-- Equation (3.57) with the actual high-moment test, integrated over the
original probability space. Smoothness, integrability, polynomial moments,
and bad-event removal are all proved; only undifferentiated HS energy
bounds on the original one-resolvent event enter. -/
theorem actualSecondCumulant_expectation [IsProbabilityMeasure μ] {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d) (m D : ℕ) (i : Fin n)
    (φ : ℕ → InternalMatrix d →L[ℂ] ℂ) (C K CB P₀ CY CT : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀) (hCY : 0 ≤ CY) (hCT : 0 ≤ CT)
    (hKs : ∀ a, ‖P.K a‖ ≤ K) (hKentries : ∀ a i j, ‖P.K a i j‖ ≤ K)
    (hB : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB)
    (hBb : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ a b, ‖U a b‖ ≤ A) →
      ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (φ N))
        (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (η : ℕ → ℝ) (hη : ∀ N, 0 < N → 0 < η N)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (hY : ∀ N, 0 < N → ∀ ω ∈ G N,
      Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent (T N i).zs (T N i).zt
        (fun a => W.X N a ω) (T N i).Ba)) ≤ CY*Real.sqrt N/(η N)*
          Real.sqrt (regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω))))
    (hT : ∀ N, 0 < N → ∀ ω ∈ G N, ∀ j,
      Real.sqrt (physicalBlockEnergy ((T N j).firstTraceCut P (fun a => W.X N a ω))) ≤
        CT*Real.sqrt N/(η N)^2*Real.sqrt (regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω)))) :
    ∀ᶠ N in atTop,
      ‖∫ ω, W.actualSecondCumulantTuple P p hP (T N i) (List.ofFn (T N)) m (φ N) (W.entryTuple N ω) ∂μ‖ ≤
        (8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
          ‖φ N‖*‖internalTraceFunctional d‖*K^2*(1+2*m*n)*CY*CT)/((N : ℝ)^2*(η N)^3)*
        (∫ ω, regularTraceSize (fun j => (T N j).matrixValue P (fun a => W.X N a ω))^(2*m+1) ∂μ)+
        ((N : ℝ)^D)⁻¹ := by
  obtain ⟨A,hA,s,hgrowth⟩ := W.actualSecondCumulantTuple_uniform_growth P p hP T m i φ C K CB P₀ r
    hK hCB hP₀ hKentries hB hBb hφ hrough
  have hroughN (N) (hN : 0 < N) (j) (b : Bool) := normPolynomialBound_of_entry_bound
    (fun z : EntryIndex k N → ℂ =>
      (P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹)
    C r hC (fun z a b' => hrough N hN j z b a b')
  let c := fun N => (8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
    ‖φ N‖*‖internalTraceFunctional d‖*K^2*(1+2*m*n)*CY*CT)/((N : ℝ)^2*(η N)^3)
  have hc (N) : 0 ≤ c N := by
    have hh := add_nonneg (W.entryCumulantBudget_nonneg (1,0)) (W.entryCumulantBudget_nonneg (0,1))
    by_cases hN : 0 < N
    · have he := hη N hN
      dsimp [c]
      positivity
    · have he : N = 0 := by omega
      simp [c,he]
  have he := W.actual_trace_weighted_channel_expectation P p hP T hroughN
    (fun N => W.actualSecondCumulantTuple P p hP (T N i) (List.ofFn (T N)) m (φ N))
    (fun N => (W.continuous_actualSecondCumulantTuple P p hP _ _ _ _).measurable)
    A s D hA hgrowth G hG htail c (fun _ => 0) (2*m+1 : ℕ) 0 (by positivity) le_rfl hc (fun _ => le_rfl) (by
      intro N hN ω hω
      have hh := W.actualSecondCumulantTuple_scale P p hP (T N) m i (φ N) (W.entryTuple N ω) hN
        K CY CT (η N) hK hCY hCT (hη N hN) hKs
        (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using hY N hN ω hω)
        (by simpa only [W.hermitianMatricesFromEntries_entryTuple] using hT N hN ω hω)
      simpa only [W.hermitianMatricesFromEntries_entryTuple,Real.rpow_natCast,zero_mul,add_zero,c,
        div_mul_eq_mul_div] using hh)
  simpa only [Real.rpow_natCast,zero_mul,add_zero,c] using he

end WignerInput
end PolynomialWigner
