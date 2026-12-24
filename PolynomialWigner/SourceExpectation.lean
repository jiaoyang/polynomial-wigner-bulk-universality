import PolynomialWigner.ActualSourceScales
import PolynomialWigner.IntegratedProjectedMomentIdentity

/-! Exceptional-event removal for the actual projected Dyson source. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem continuous_actualEntryDefectTuple {d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m : ℕ) (φ : InternalMatrix d →L[ℂ] ℂ) :
    Continuous (W.actualEntryDefectTuple (N := N) P p hP T l m φ) := by
  apply Continuous.add _ (W.continuous_actualSecondCumulantTuple P p hP T l m φ)
  apply continuous_finset_sum
  intro v _
  apply Continuous.sub _ (continuous_const.mul (continuous_actualEntryMomentDerivative P p hP T l m _ v _))
  apply Continuous.mul _ (continuous_actualEntryMomentDerivative P p hP T l m _ v _)
  cases v.2 <;> simp only [entryCoordinate,Bool.false_eq_true,ite_false,ite_true]
  · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply v.1))
  · exact Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply v.1))

theorem continuous_actualProjectedSourceTuple {d N n : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : Fin n → TwoResolventTraceData d)
    (m : ℕ) (i : Fin n) (φ : InternalMatrix d →L[ℂ] ℂ) :
    Continuous (W.actualProjectedSourceTuple (N := N) P p hP (T i) (List.ofFn T) m φ) := by
  apply Continuous.sub _ (W.continuous_actualEntryDefectTuple P p hP (T i) (List.ofFn T) m φ)
  apply Continuous.mul ((T i).continuous_matrixValue_hermitian P p hP)
  simp_rw [actualHighMomentTest_ofFn]
  apply Continuous.mul (((T i).continuous_matrixValue_hermitian P p hP).star)
  apply Complex.continuous_ofReal.comp
  apply Continuous.pow
  apply Real.continuous_sqrt.comp
  apply Continuous.add continuous_const
  apply continuous_finset_sum
  intro j _
  exact ((T j).continuous_matrixValue_hermitian P p hP).norm.pow 2

/-- A finite collection of real powers of the genuine trace energy is
integrated with a negligible exceptional error. Every required moment is
proved from the original entry assumptions. -/
theorem actual_trace_finite_weighted_channel_expectation [IsProbabilityMeasure μ]
    {d n : ℕ} {ι : Type*} [Fintype ι]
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
    (c : ℕ → ι → ℝ) (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ N j, 0 ≤ c N j)
    (hgood : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖F N (W.entryTuple N ω)‖ ≤ ∑ j,
        c N j * regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))^(a j)) :
    ∀ᶠ N in atTop,
      ‖∫ ω, F N (W.entryTuple N ω) ∂μ‖ ≤
        (∑ j, c N j * (∫ ω, regularTraceSize (fun i => (T N i).matrixValue P
          (fun r => W.X N r ω))^(a j) ∂μ))+((N : ℝ)^D)⁻¹ := by
  let Z := fun N ω => regularTraceSize (fun i => (T N i).matrixValue P (fun r => W.X N r ω))
  have hi (N) (hN : 0 < N) (j) : Integrable (fun ω => c N j*Z N ω^(a j)) μ :=
    (W.integrable_actualTraceSize_rpow P p hP (T N) (hrough N hN) (a j) (ha j)).const_mul _
  have he := W.tuple_observable_good_event_expectation F hF A s D hA hgrowth G hG htail
    (fun N ω => ∑ j, c N j*Z N ω^(a j))
    (fun N hN => integrable_finset_sum _ (fun j _ => hi N hN j))
    (fun N ω => Finset.sum_nonneg (fun j _ => mul_nonneg (hc N j)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_regularTraceSize _)) _))) hgood
  filter_upwards [he,eventually_ge_atTop 1] with N heN hN
  have hNpos : 0 < N := by omega
  simpa only [integral_finset_sum _ (fun j _ => hi N hNpos j),integral_const_mul] using heN

/-- The actual projected Dyson source is integrated from the ordinary event
estimates. The source identity, energy powers, rough moments, integrability,
and arbitrary-power exceptional error are all derived internally. -/
theorem actualProjectedSource_expectation [IsProbabilityMeasure μ] {d n : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → Fin n → TwoResolventTraceData d) (m R : ℕ) (i : Fin n)
    (Ms Mt D : ℕ → InternalMatrix d) (E : ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N j, (∑ a, ∑ b, ‖(T N j).Ba a b‖) ≤ CB)
    (hBb : ∀ N j, (∑ a, ∑ b, ‖(T N j).Bb a b‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ a b, ‖U a b‖ ≤ A) →
      ‖physicalWordFunctional (normalizedPhysicalTraceFunctional N (internalLeftTraceFunctional (D N*Ms N)))
        (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ j, ∀ (z : EntryIndex k N → ℂ) (b : Bool) a b',
      ‖((P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹) a b'‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r)
    (hDyson : ∀ N, 0 < N → Ms N*(P.K₀-E•distinguished d-varianceMap P.K (Ms N)) = 1)
    (hD : ∀ N, 0 < N → D N-varianceMap P.K (Mt N*D N*Ms N) = (T N i).Bb)
    (η CG CY V ε A B : ℕ → ℝ) (hη : ∀ N, 0 < η N)
    (hCG : ∀ N, 0 ≤ CG N) (hCY : ∀ N, 0 ≤ CY N) (hV : ∀ N, 0 ≤ V N)
    (hε : ∀ N, 0 ≤ ε N) (hA : ∀ N, 0 ≤ A N) (hB₀ : ∀ N, 0 ≤ B N)
    (hv : ∀ N, 0 < N → ∀ r j, W.diagonalVarianceProfile N r j ≤ V N)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (hs : ∀ N, 0 < N → ∀ ω ∈ G N,
      Real.sqrt (physicalBlockEnergy (P.physicalResolvent (T N i).zs (fun r => W.X N r ω))) ≤
        CG N*Real.sqrt N/Real.sqrt (η N))
    (ht : ∀ N, 0 < N → ∀ ω ∈ G N,
      Real.sqrt (physicalBlockEnergy (P.physicalResolvent (T N i).zt (fun r => W.X N r ω))) ≤
        CG N*Real.sqrt N/Real.sqrt (η N))
    (hy : ∀ N, 0 < N → ∀ ω ∈ G N,
      Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent (T N i).zs (T N i).zt
        (fun r => W.X N r ω) (T N i).Ba)) ≤ CY N*Real.sqrt N/(η N)*
        Real.sqrt (regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))))
    (hmean : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalTwoResolvent (T N i).zs (T N i).zt
        (fun r => W.X N r ω) (T N i).Ba)‖ ≤
        A N*(regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))+B N))
    (hds : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (T N i).zs (fun r => W.X N r ω))-Ms N‖ ≤ ε N)
    (hdt : ∀ N, 0 < N → ∀ ω ∈ G N,
      ‖physicalBlockMean (N : ℂ)⁻¹ (P.physicalResolvent (T N i).zt (fun r => W.X N r ω))-Mt N‖ ≤ ε N)
    (hgap : ∀ N, 0 < N → ‖(T N i).zs-E‖ ≤ η N) :
    let φ := fun N => internalLeftTraceFunctional (D N*Ms N)
    let a := fun N => projectedSourceLeading P (φ N) (η N) (ε N) (A N)
    let b := fun N => ‖φ N‖*‖(T N i).Ba‖*(‖Mt N‖+ε N)+a N*B N
    let c := fun N => (2*‖φ N‖*(V N+3)*(∑ r, ‖P.K r‖^2)*CG N*CY N)/
      ((N : ℝ)*η N*Real.sqrt (η N))
    let Z := fun N ω => regularTraceSize (fun j => (T N j).matrixValue P (fun r => W.X N r ω))
    ∀ᶠ N in atTop,
      ‖∫ ω, W.actualProjectedSourceTuple P p hP (T N i) (List.ofFn (T N)) m (φ N) (W.entryTuple N ω) ∂μ‖ ≤
        a N*(∫ ω, Z N ω^(2*m+2) ∂μ)+b N*(∫ ω, Z N ω^(2*m+1) ∂μ)+
        c N*(∫ ω, Z N ω^((2*m+1 : ℕ)+(1/2 : ℝ)) ∂μ)+((N : ℝ)^R)⁻¹ := by
  dsimp only
  let φ := fun N => internalLeftTraceFunctional (D N*Ms N)
  let a := fun N => projectedSourceLeading P (φ N) (η N) (ε N) (A N)
  let b := fun N => ‖φ N‖*‖(T N i).Ba‖*(‖Mt N‖+ε N)+a N*B N
  let c := fun N => (2*‖φ N‖*(V N+3)*(∑ r, ‖P.K r‖^2)*CG N*CY N)/
    ((N : ℝ)*η N*Real.sqrt (η N))
  let cs : ℕ → Fin 3 → ℝ := fun N => ![a N,b N,c N]
  let qs : Fin 3 → ℝ := ![(2*m+2 : ℕ),(2*m+1 : ℕ),(2*m+1 : ℕ)+(1/2 : ℝ)]
  obtain ⟨F,hF,s,hgrowth⟩ := W.actualProjectedSourceTuple_uniform_growth P p hP T m i φ
    C K CB P₀ r hC hK hCB hP₀ hKentries hB hBb hφ hrough
  have hroughN (N) (hN : 0 < N) (j) (b : Bool) := normPolynomialBound_of_entry_bound
    (fun z : EntryIndex k N → ℂ =>
      (P.evaluate (if b then (T N j).zt else (T N j).zs) (hermitianMatricesFromEntries z))⁻¹)
    C r hC (fun z a b' => hrough N hN j z b a b')
  have hcs (N) (j : Fin 3) : 0 ≤ cs N j := by
    have hεN := hε N
    have hAN := hA N
    have hBN := hB₀ N
    have hVN := hV N
    have hCGN := hCG N
    have hCYN := hCY N
    have hηN := hη N
    fin_cases j <;> simp only [cs,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    all_goals dsimp [a,b,c,projectedSourceLeading]; positivity
  have he := W.actual_trace_finite_weighted_channel_expectation P p hP T hroughN
    (fun N => W.actualProjectedSourceTuple P p hP (T N i) (List.ofFn (T N)) m (φ N))
    (fun N => (W.continuous_actualProjectedSourceTuple P p hP (T N) m i (φ N)).measurable)
    F s R hF hgrowth G hG htail cs qs
    (by intro j; fin_cases j <;> simp [qs] <;> positivity) hcs ?_
  · filter_upwards [he] with N heN
    simp only [cs,qs,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero,Real.rpow_natCast] at heN
    simpa only [a,b,c,φ,add_assoc] using heN
  · intro N hN ω hω
    have hh := W.actualProjectedSourceTuple_scale P p hP (T N) m i (Ms N) (Mt N) (D N) E hN ω
      (hDyson N hN) (hD N hN) (η N) (CG N) (CY N) (V N) (ε N) (A N) (B N)
      (hη N) (hCG N) (hCY N) (hV N) (hε N) (hA N) (hB₀ N) (hv N hN)
      (hs N hN ω hω) (ht N hN ω hω) (hy N hN ω hω) (hmean N hN ω hω)
      (hds N hN ω hω) (hdt N hN ω hω) (hgap N hN)
    dsimp only at hh
    simp only [cs,qs,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero,Real.rpow_natCast]
    apply hh.trans_eq
    dsimp only [a,b,c,φ]
    ring

end WignerInput
end PolynomialWigner
