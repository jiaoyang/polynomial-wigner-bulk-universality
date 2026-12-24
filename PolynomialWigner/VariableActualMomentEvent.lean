import PolynomialWigner.VariableSecondCumulant
import PolynomialWigner.SourceExpectation
import PolynomialWigner.ActualRegularMeanBound

/-! Original-event data with size-dependent undifferentiated energy bounds.
This extends the fixed-energy packet without changing its existing API. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A transparent packet of undifferentiated original-event estimates.
There is no cumulant identity, derivative estimate, source estimate,
integrability assumption, or moment conclusion in this packet. -/
structure VariableActualMomentEvent {k d n : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (W : WignerInput k β Ω μ) (P : Pencil k d)
    (T : ℕ → Fin n → TwoResolventTraceData d) (m R : ℕ) where
  Crough : ℝ
  K : ℝ
  CB : ℝ
  P₀ : ℝ
  M₀ : ℝ
  CGs : ℕ → ℝ
  CY : ℕ → ℝ
  CT : ℕ → ℝ
  V : ℝ
  A : ℝ
  r : ℕ
  nonneg : 0 ≤ Crough ∧ 0 ≤ K ∧ 0 ≤ CB ∧ 0 ≤ P₀ ∧ 0 ≤ M₀ ∧ (∀ N, 0 ≤ CGs N) ∧ (∀ N, 0 ≤ CY N) ∧ (∀ N, 0 ≤ CT N) ∧ 0 ≤ V ∧ 0 ≤ A
  Ms : ℕ → Fin n → InternalMatrix d
  Mt : ℕ → Fin n → InternalMatrix d
  D : ℕ → Fin n → InternalMatrix d
  E : ℂ
  η : ℕ → ℝ
  ε : ℕ → ℝ
  B : ℕ → ℝ
  M : ℕ → ℝ
  Q₂ : ℕ → ℝ
  E₂ : ℕ → ℝ
  Q₃ : ℕ → ℝ
  E₃ : ℕ → ℝ
  CG : ℕ → ℝ
  Ccut : ℕ → ℝ
  eta_pos : ∀ N, 0 < η N
  eta_le_one : ∀ N, 0 < N → η N ≤ 1
  epsilon_nonneg : ∀ N, 0 ≤ ε N
  B_nonneg : ∀ N, 0 ≤ B N
  M_nonneg : ∀ N, 0 ≤ M N
  Q₂_nonneg : ∀ N, 0 ≤ Q₂ N
  E₂_nonneg : ∀ N, 0 ≤ E₂ N
  CG_nonneg : ∀ N, 0 ≤ CG N
  weak_scale : ∀ (N : ℕ), 0 < N → 1 ≤ (Real.sqrt N)^3*(η N)^2
  K_entries : ∀ r i j, ‖P.K r i j‖ ≤ K
  K_norm : ∀ r, ‖P.K r‖ ≤ K
  Ba_bound : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB
  Bb_bound : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀
  functional : ∀ N, 0 < N → ∀ j, ∀ v : EntryIndex k N × Bool, ∀ U H,
    0 ≤ H → (∀ a b, ‖U a b‖ ≤ H) →
    ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (internalLeftTraceFunctional (D N j*Ms N j)))
      (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*H
  rough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
    ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
      Crough*((N : ℝ)*entryNormEnvelope z)^r
  dyson : ∀ N, 0 < N → ∀ j, Ms N j*(P.K₀-E•distinguished d-varianceMap P.K (Ms N j)) = 1
  stable : ∀ N, 0 < N → ∀ j, D N j-varianceMap P.K (Mt N j*D N j*Ms N j) = (T N j).Bb
  variance : ∀ N, 0 < N → ∀ r i, W.diagonalVarianceProfile N r i ≤ V
  gap : ∀ N, 0 < N → ∀ j, ‖(T N j).zs-E‖ ≤ η N
  cut_budget : ∀ N j, ActualCutBudget k d (2*((2*m+2)+R+3)) (M N) K
    ‖internalLeftTraceFunctional (D N j*Ms N j)‖ (Q₂ N) (E₂ N) (Q₃ N) (E₃ N) (CG N)
    (Ccut N) W.entryCumulantBudget
  good : ℕ → Set Ω
  measurable_good : ∀ N, MeasurableSet (good N)
  tail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (good N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹)
  single : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j, ∀ (b : Bool) a b',
    ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (fun r => W.X N r ω))⁻¹) a b'‖ ≤ M₀
  single_energy : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j, ∀ b : Bool,
    Real.sqrt (physicalBlockEnergy (P.physicalResolvent (if b then (T N j).zt else (T N j).zs)
      (fun r => W.X N r ω))) ≤ CGs N*Real.sqrt N/Real.sqrt (η N)
  pair_energy : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j,
    Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent (T N j).zs (T N j).zt
      (fun r => W.X N r ω) (T N j).Ba)) ≤ CY N*Real.sqrt N/(η N)*
      Real.sqrt (regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω)))
  first_trace_energy : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j,
    Real.sqrt (physicalBlockEnergy ((T N j).firstTraceCut P (fun r => W.X N r ω))) ≤
      CT N*Real.sqrt N/(η N)^2*Real.sqrt (regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω)))
  mean_pair : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j,
    ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalTwoResolvent (T N j).zs (T N j).zt
      (fun r => W.X N r ω) (T N j).Ba)‖ ≤
      A*(regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))+B N)
  averaged : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j, ∀ b : Bool,
    ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (if b then (T N j).zt else (T N j).zs)
      (fun r => W.X N r ω))-(if b then Mt N j else Ms N j)‖ ≤ ε N
  words : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j,
    RegularWordCutBounds P (T N j) (W.entryTuple N ω) (M N) (η N)
      (regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω)))
      (Q₂ N) (E₂ N) (Q₃ N) (E₃ N)
  offdiagonal : ∀ N, 0 < N → ∀ ω ∈ good N, ∀ j, ∀ (s : Bool) a b, a ≠ b →
    ‖P.physicalResolvent (if s then (T N j).zt else (T N j).zs)
      (hermitianMatricesFromEntries (W.entryTuple N ω)) a b‖ ≤ CG N/(Real.sqrt N*Real.sqrt (η N))

namespace VariableActualMomentEvent
variable {k d n m R : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {W : WignerInput k β Ω μ} {P : Pencil k d} {T : ℕ → Fin n → TwoResolventTraceData d}
variable (H : VariableActualMomentEvent W P T m R)

def functionalMap (N : ℕ) (i : Fin n) := internalLeftTraceFunctional (H.D N i*H.Ms N i)
def truncation (_H : VariableActualMomentEvent W P T m R) : ℕ := 2*((2*m+2)+R+3)
def energy (_H : VariableActualMomentEvent W P T m R) (N : ℕ) (ω : Ω) := regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))
def leading (N : ℕ) (i : Fin n) := WignerInput.projectedSourceLeading P (H.functionalMap N i) (H.η N) (H.ε N) H.A
def lowerSource (N : ℕ) (i : Fin n) :=
  ‖H.functionalMap N i‖*‖(T N i).Ba‖*(‖H.Mt N i‖+H.ε N)+H.leading N i*H.B N
def halfSource (N : ℕ) (i : Fin n) :=
  (2*‖H.functionalMap N i‖*(H.V+3)*(∑ r, ‖P.K r‖^2)*H.CGs N*H.CY N)/
    ((N : ℝ)*H.η N*Real.sqrt (H.η N))
def second (N : ℕ) (i : Fin n) :=
  (8*(k : ℝ)*(W.entryCumulantBudget (1,0)+W.entryCumulantBudget (0,1))*
    ‖H.functionalMap N i‖*‖internalTraceFunctional d‖*H.K^2*(1+2*m*n)*H.CY N*H.CT N)/
      ((N : ℝ)^2*(H.η N)^3)
def higherHalf (N : ℕ) := nonlinearCutConstant m n H.truncation (H.Ccut N)/
  ((N : ℝ)*H.η N*Real.sqrt (H.η N))
def higherLower (N : ℕ) := nonlinearCutConstant m n H.truncation (H.Ccut N)/
  ((N : ℝ)^2*(H.η N)^3)

/-- Only the original one-resolvent rough growth is needed for every actual
fractional trace moment in the assembled inequality. -/
theorem rough_polynomial (H : VariableActualMomentEvent W P T m R) (N : ℕ) (hN : 0 < N) (i : Fin n) (b : Bool) :
    NormPolynomialBound entryNormEnvelope (fun z : EntryIndex k N → ℂ =>
      (P.evaluate (if b then (T N i).zt else (T N i).zs) (hermitianMatricesFromEntries z))⁻¹) :=
  normPolynomialBound_of_entry_bound _ H.Crough H.r H.nonneg.1 (fun z a b' => H.rough N hN i z b a b')

/-- The event packet yields the genuine source expectation, rather than
postulating a bound on a formal source channel. -/
theorem source_expectation [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (i : Fin n) :
    ∀ᶠ N in atTop,
      ‖∫ ω, W.actualProjectedSourceTuple P p hP (T N i) (List.ofFn (T N)) m (H.functionalMap N i)
        (W.entryTuple N ω) ∂μ‖ ≤
      H.leading N i*(∫ ω, H.energy N ω^(2*m+2) ∂μ)+
      H.lowerSource N i*(∫ ω, H.energy N ω^(2*m+1) ∂μ)+
      H.halfSource N i*(∫ ω, H.energy N ω^((2*m+1 : ℕ)+(1/2 : ℝ)) ∂μ)+((N : ℝ)^R)⁻¹ := by
  rcases H.nonneg with ⟨hC,hK,hCB,hP₀,_hM,hCG,hCY,_hCT,hV,hA⟩
  exact W.actualProjectedSource_expectation P p hP T m R i
    (fun N => H.Ms N i) (fun N => H.Mt N i) (fun N => H.D N i) H.E
    H.Crough H.K H.CB H.P₀ H.r hC hK hCB hP₀ H.K_entries H.Ba_bound H.Bb_bound
    (fun N hN => H.functional N hN i) H.rough
    (fun N hN => H.dyson N hN i) (fun N hN => H.stable N hN i)
    H.η H.CGs H.CY (fun _ => H.V) H.ε (fun _ => H.A) H.B
    H.eta_pos hCG hCY (fun _ => hV) H.epsilon_nonneg (fun _ => hA) H.B_nonneg
    H.variance H.good H.measurable_good H.tail
    (fun N hN ω hω => H.single_energy N hN ω hω i false)
    (fun N hN ω hω => H.single_energy N hN ω hω i true)
    (fun N hN ω hω => H.pair_energy N hN ω hω i)
    (fun N hN ω hω => H.mean_pair N hN ω hω i)
    (fun N hN ω hω => H.averaged N hN ω hω i false)
    (fun N hN ω hω => H.averaged N hN ω hω i true)
    (fun N hN => H.gap N hN i)

theorem second_expectation [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (i : Fin n) :
    ∀ᶠ N in atTop,
      ‖∫ ω, W.actualSecondCumulantTuple P p hP (T N i) (List.ofFn (T N)) m (H.functionalMap N i)
        (W.entryTuple N ω) ∂μ‖ ≤
      H.second N i*(∫ ω, H.energy N ω^(2*m+1) ∂μ)+((N : ℝ)^R)⁻¹ := by
  rcases H.nonneg with ⟨hC,hK,hCB,hP₀,_hM,_hCG,hCY,hCT,_hV,_hA⟩
  exact W.actualSecondCumulant_expectation_variable_energy P p hP T m R i (fun N => H.functionalMap N i)
    H.Crough H.K H.CB H.P₀ H.CY H.CT H.r hC hK hCB hP₀ hCY hCT H.K_norm H.K_entries
    H.Ba_bound H.Bb_bound (fun N hN => H.functional N hN i) H.rough H.η (fun N _ => H.eta_pos N)
    H.good H.measurable_good H.tail (fun N hN ω hω => H.pair_energy N hN ω hω i) H.first_trace_energy

theorem higher_expectation [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (i : Fin n) :
    ∀ᶠ N in atTop,
      ‖∫ ω, W.actualHigherCumulantTuple P p hP (T N i) (List.ofFn (T N)) m H.truncation
        (normalizedPhysicalTraceFunctional N (H.functionalMap N i)) (W.entryTuple N ω) ∂μ‖ ≤
      H.higherHalf N*(∫ ω, H.energy N ω^((2*m+1 : ℕ)+(1/2 : ℝ)) ∂μ)+
      H.higherLower N*(∫ ω, H.energy N ω^(2*m+1) ∂μ)+((N : ℝ)^R)⁻¹ := by
  rcases H.nonneg with ⟨hC,hK,hCB,hP₀,_hM,_hCG,_hCY,_hCT,_hV,_hA⟩
  have hh := W.actualHigherCumulant_expectation_of_words P p hP T i m H.truncation R
    (fun N => H.functionalMap N i) H.Crough H.K H.CB H.P₀ H.r hC hK hCB hP₀
    H.K_entries H.K_norm H.Ba_bound H.Bb_bound (fun N hN => H.functional N hN i) H.rough
    H.η H.M H.Q₂ H.E₂ H.Q₃ H.E₃ H.CG H.Ccut (fun N _ => H.eta_pos N) H.eta_le_one
    H.M_nonneg H.Q₂_nonneg H.E₂_nonneg H.CG_nonneg H.weak_scale (fun N => H.cut_budget N i)
    H.good H.measurable_good H.tail H.words H.offdiagonal
  filter_upwards [hh,eventually_ge_atTop 1] with N hhN hN
  have hNpos : 0 < N := by omega
  have hg : ∀ S ∈ T N i::List.ofFn (T N), ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) := by
    intro S hS b
    rcases List.mem_cons.mp hS with hS | hS
    · subst S; exact H.rough_polynomial N hNpos i b
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hS; exact H.rough_polynomial N hNpos j b
  rw [W.integral_actualHigherCumulantTuple P p hP (T N i) (List.ofFn (T N)) m H.truncation
    (normalizedPhysicalTraceFunctional N (H.functionalMap N i)) hg]
  exact hhN

theorem remainder_bound [IsProbabilityMeasure μ] (p : NCPolynomial k) (hP : P.Realizes p)
    (i : Fin n) :
    ∀ᶠ N in atTop,
      ‖W.actualMomentCumulantResidual (N := N) P p hP (T N i) (List.ofFn (T N)) m H.truncation
        (normalizedPhysicalTraceFunctional N (H.functionalMap N i))‖ ≤ ((N : ℝ)^R)⁻¹ := by
  rcases H.nonneg with ⟨hC,hK,hCB,hP₀,hM,_hCG,_hCY,_hCT,_hV,_hA⟩
  have hm (N) (S : TwoResolventTraceData d) (hS : S ∈ T N i::List.ofFn (T N)) : ∃ j, S=T N j := by
    rcases List.mem_cons.mp hS with hS | hS
    · exact ⟨i,hS⟩
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hS; exact ⟨j,hj.symm⟩
  apply W.actual_moment_remainder_negligible_family_of_original P p hP
    (fun N => T N i) (fun N => List.ofFn (T N)) n m R (fun _ => List.length_ofFn)
    (fun N => normalizedPhysicalTraceFunctional N (H.functionalMap N i))
    H.Crough H.M₀ H.K H.CB H.P₀ H.r hC hM hK hCB hP₀ H.K_entries
    (fun N S hS => by obtain ⟨j,rfl⟩ := hm N S hS; exact H.Ba_bound N j)
    (fun N S hS => by obtain ⟨j,rfl⟩ := hm N S hS; exact H.Bb_bound N j)
    (fun N hN => H.functional N hN i)
    (fun N hN S hS => by obtain ⟨j,rfl⟩ := hm N S hS; exact H.rough N hN j)
    H.good H.measurable_good
    (fun N hN ω hω S hS => by obtain ⟨j,rfl⟩ := hm N S hS; exact H.single N hN ω hω j)
  intro q
  filter_upwards [H.tail q] with N hN
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN
  simpa only [measureReal_def,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))] using hh

end VariableActualMomentEvent
end PolynomialWigner
