import PolynomialWigner.ArbitraryTwoResolventLaw

/-! Uniformly bounded, N-dependent deterministic regular observables are
covered by the same finite canonical moment system. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

 theorem internal_entry_norm_sum_le {d : ℕ} (A : InternalMatrix d) (C : ℝ)
    (hA : ‖A‖≤C) : (∑a,∑b,‖A b a‖)≤((d+1:ℕ):ℝ)^2*C := by
  calc
    _ ≤ ∑a:Fin (d+1),∑b:Fin (d+1),C := by
      exact Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun b _=>(matrix_entry_le_opNorm A b a).trans hA
    _ = _ := by simp; ring

 theorem canonicalRegularFamily_unit_bound {k d N : ℕ} (P : Pencil k d)
    (b : BoundaryData d) (E η : ℝ) (hη : 0<η)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (A B : InternalMatrix d)
    (hA : Matrix.trace (b.P*A)=0) (hB : Matrix.trace (b.P*B)=0)
    (hAn : ‖A‖≤1) (hBn : ‖B‖≤1) (s t : Bool) :
    ‖Matrix.trace (B*physicalBlockMean (N:ℂ)⁻¹
      (P.physicalTwoResolvent (schurSignedParameter E η s) (schurSignedParameter E η t) X A))‖≤
      ((d+1:ℕ):ℝ)^4*regularTraceSize (fun j=>(canonicalRegularFamily b E η hη j).matrixValue P X) := by
  apply (canonicalRegularFamily_arbitrary_bound P b E η hη X A B hA hB s t).trans
  have ha := internal_entry_norm_sum_le A 1 hAn
  have hb := internal_entry_norm_sum_le B 1 hBn
  have hc : (∑a,∑b,‖A b a‖)*(∑c,∑e,‖B e c‖)≤((d+1:ℕ):ℝ)^4 := by
    have hh := mul_le_mul ha hb (by positivity) (by positivity)
    convert hh using 1 <;> ring
  exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans (one_le_regularTraceSize _))

 theorem canonicalRegularFinFamily_uniform_stochasticallyDominated
    {k d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Pencil k d) (b : BoundaryData d) (E : ℝ) (η : ℕ → ℝ) (hη : ∀N,0<η N)
    (X : (N : ℕ) → Ω → Fin k → Matrix (Fin N) (Fin N) ℂ)
    (A B : ℕ → InternalMatrix d)
    (hA : ∀N,Matrix.trace (b.P*A N)=0) (hB : ∀N,Matrix.trace (b.P*B N)=0)
    (hAn : ∀N,‖A N‖≤1) (hBn : ∀N,‖B N‖≤1) (s t : Bool)
    (hZ : StochasticallyDominated μ
      (fun N ω=>regularTraceSize (fun j=>(canonicalRegularFinFamily b E (η N) (hη N) j).matrixValue P (X N ω)))
      (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>
      ‖Matrix.trace (B N*physicalBlockMean (N:ℂ)⁻¹
        (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
          (schurSignedParameter E (η N) t) (X N ω) (A N)))‖) (fun _=>1) := by
  apply (hZ.const_mul (((d+1:ℕ):ℝ)^4)).mono _ (Eventually.of_forall fun _=>le_rfl)
  apply Eventually.of_forall
  intro N ω
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg (by positivity)
    (zero_le_one.trans (one_le_regularTraceSize _))),canonicalRegularFinFamily_energy]
  exact canonicalRegularFamily_unit_bound P b E (η N) (hη N) (X N ω) (A N) (B N)
    (hA N) (hB N) (hAn N) (hBn N) s t

 theorem MinimalDeterministicData.regularTwoResolvent_uniform {k d : ℕ}
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : NCPolynomial k} {hp : SelfAdjointPolynomial p} {P : Pencil k d} {D : DysonData P}
    (A : MinimalDeterministicData p hp P D) (W : WignerInput k β Ω μ)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b)
    (R a v M : ℝ) (ha : 0≤a) (hv : 0≤v) (hM : 0≤M)
    (hSchur : UniformSchurControl P R a v) :
    ∃ c : ℝ,0<c ∧ ∀ η : ℕ → ℝ,∀ hη : ∀ N,0<η N,
      (∀ N,0<N → η N≤1) →
      (∀ N : ℕ,0<N → (N:ℝ)^(-(2/3:ℝ))≤η N) →
      (∀ᶠ N in atTop,η N≤c) →
      (∀ ρ : ℝ,0<ρ → Nonempty (OrdinaryResolventEvent W P D E η R M ρ)) →
      ∀ Ba Bb : ℕ → InternalMatrix d,
      (∀N,Matrix.trace (b.P*Ba N)=0) → (∀N,Matrix.trace (b.P*Bb N)=0) →
      (∀N,‖Ba N‖≤1) → (∀N,‖Bb N‖≤1) →
      ∀ s t : Bool,StochasticallyDominated μ
        (fun N ω=>‖Matrix.trace (Bb N*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (schurSignedParameter E (η N) s)
            (schurSignedParameter E (η N) t) (fun r=>W.X N r ω) (Ba N)))‖) (fun _=>1) := by
  obtain ⟨c,hc,hZ⟩ := A.regularTraceSize_stochasticallyDominated W E b hR R a v M ha hv hM hSchur
  refine ⟨c,hc,?_⟩
  intro η hη hηone hlo hsmall hO Ba Bb hBa hBb hBan hBbn s t
  exact canonicalRegularFinFamily_uniform_stochasticallyDominated P b E η hη
    (fun N ω r=>W.X N r ω) Ba Bb hBa hBb hBan hBbn s t (hZ η hη hηone hlo hsmall hO)

end PolynomialWigner
