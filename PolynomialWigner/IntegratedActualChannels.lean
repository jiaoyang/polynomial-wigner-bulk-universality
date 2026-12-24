import PolynomialWigner.ActualMomentEnergy

/-! Integrating the genuine cumulant channels after the entry expansion. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A two-power pointwise estimate on the actual resolvent trace energy
passes to expectation, with every fractional moment and exceptional-event
integral justified from the Wigner assumptions. -/
theorem actual_trace_weighted_channel_expectation {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d)
    (hrough : ∀ N, 0 < N → ∀ i, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then (T N i).zt else (T N i).zs) (hermitianMatricesFromEntries z))⁻¹))
    (F : ∀ N, (EntryIndex k N → ℂ) → ℂ) (hF : ∀ N, Measurable (F N))
    (A : ℝ) (s D : ℕ) (hA : 0 ≤ A)
    (hgrowth : ∀ N, 0 < N → ∀ z, ‖F N z‖ ≤ A*((N : ℝ)*entryNormEnvelope z)^s)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (c₁ c₂ : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc₁ : ∀ N, 0 ≤ c₁ N) (hc₂ : ∀ N, 0 ≤ c₂ N)
    (hgood : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖F N (W.entryTuple N ω)‖ ≤
        c₁ N * regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^a+
        c₂ N * regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^b) :
    ∀ᶠ N in atTop,
      ‖∫ ω, F N (W.entryTuple N ω) ∂μ‖ ≤
        c₁ N * (∫ ω, regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^a ∂μ)+
        c₂ N * (∫ ω, regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^b ∂μ)+
        ((N : ℝ)^D)⁻¹ := by
  let Z := fun N ω => regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))
  have hi (N) (hN : 0 < N) (q : ℝ) (hq : 0 ≤ q) :
      Integrable (fun ω => Z N ω^q) μ :=
    W.integrable_actualTraceSize_rpow P p hP (T N) (hrough N hN) q hq
  have he := W.tuple_observable_good_event_expectation F hF A s D hA hgrowth G hG htail
    (fun N ω => c₁ N*Z N ω^a+c₂ N*Z N ω^b)
    (fun N hN => ((hi N hN a ha).const_mul _).add ((hi N hN b hb).const_mul _))
    (fun N ω => add_nonneg
      (mul_nonneg (hc₁ N) (Real.rpow_nonneg
        (zero_le_one.trans (one_le_regularTraceSize _)) _))
      (mul_nonneg (hc₂ N) (Real.rpow_nonneg
        (zero_le_one.trans (one_le_regularTraceSize _)) _))) hgood
  filter_upwards [he,eventually_ge_atTop 1] with N heN hN
  have hNpos : 0 < N := by omega
  simpa only [integral_add ((hi N hNpos a ha).const_mul _)
    ((hi N hNpos b hb).const_mul _),integral_const_mul] using heN

/-- The nonlinear channel in (3.48), with actual cumulants and actual smooth
resolvent derivatives. Its rough moments are derived internally; the only
pointwise input is the cut estimate on the original good event. -/
theorem actualHigherCumulant_expectation {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d) (i : Fin n) (m L D : ℕ)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB)
    (hBb : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ a b, ‖U a b‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (c₁ c₂ : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc₁ : ∀ N, 0 ≤ c₁ N) (hc₂ : ∀ N, 0 ≤ c₂ N)
    (hgood : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖W.actualHigherCumulantTuple P p hP (T N i) (List.ofFn (T N)) m L (φ N) (W.entryTuple N ω)‖ ≤
        c₁ N * regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))^a+
        c₂ N * regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))^b) :
    ∀ᶠ N in atTop,
      ‖∑ v : EntryIndex k N × Bool, ∑ q ∈ cumulantNonlinearOrders L,
        W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP (T N i) (List.ofFn (T N)) m (φ N) v q
            (W.entryTuple N ω) ∂μ‖ ≤
        c₁ N * (∫ ω, regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))^a ∂μ)+
        c₂ N * (∫ ω, regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))^b ∂μ)+
        ((N : ℝ)^D)⁻¹ := by
  have hmem (N) (S : TwoResolventTraceData d) (hS : S ∈ T N i::List.ofFn (T N)) :
      ∃ j, S = T N j := by
    rcases List.mem_cons.mp hS with hS | hS
    · exact ⟨i,hS⟩
    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp hS
      exact ⟨j,hj.symm⟩
  obtain ⟨A,hA,s,hgrowth⟩ := W.actualHigherCumulantTuple_uniform_growth P p hP
    (fun N => T N i) (fun N => List.ofFn (T N)) n m L (fun N => List.length_ofFn)
    φ C K CB P₀ r hC hK hCB hP₀ hKentries
    (fun N S hS => by obtain ⟨j,rfl⟩ := hmem N S hS; exact hB N j)
    (fun N S hS => by obtain ⟨j,rfl⟩ := hmem N S hS; exact hBb N j) hφ
    (fun N hN S hS => by obtain ⟨j,rfl⟩ := hmem N S hS; exact hrough N hN j)
  have hroughN (N) (hN : 0 < N) (j) (b : Bool) := normPolynomialBound_of_entry_bound
    (fun z : EntryIndex k N → ℂ =>
      (P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹)
    C r hC (fun z a b' => hrough N hN j z b a b')
  have he := W.actual_trace_weighted_channel_expectation P p hP T hroughN
    (fun N => W.actualHigherCumulantTuple P p hP (T N i) (List.ofFn (T N)) m L (φ N))
    (fun N => (W.continuous_actualHigherCumulantTuple P p hP _ _ _ _ _).measurable)
    A s D hA hgrowth G hG htail c₁ c₂ a b ha hb hc₁ hc₂ hgood
  filter_upwards [he,eventually_ge_atTop 1] with N heN hN
  rw [W.integral_actualHigherCumulantTuple P p hP (T N i) (List.ofFn (T N)) m L (φ N)
    (fun S hS b => by obtain ⟨j,rfl⟩ := hmem N S hS; exact hroughN N (by omega) j b)] at heN
  exact heN

end WignerInput
end PolynomialWigner
