import PolynomialWigner.SingleHigherGrowth
import PolynomialWigner.UniformStochasticExpectation

/-! Expected higher-cumulant errors of the actual single-resolvent product.
Rough polynomial moments are derived from Wigner moments; no microscopic
moment convergence or expected cumulant bound is assumed. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem singleHigherCumulantTuple_expectation_rate [IsProbabilityMeasure μ] {d : ℕ} {ι : Type*}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (S : ℕ → ι → SingleResolventTraceData d) (l : List ι)
    (L : ℕ) (K B : ℝ) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (M : ℕ → Ω → ℝ) (hM : ∀ N ω,0≤M N ω)
    (hMsd : StochasticallyDominated μ M (fun _=>1))
    (hζG : ∀ N,0<N →∀ ω i j,‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (hG : ∀ N,0<N →∀ ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (C : ℝ) (r : ℕ) (hC : 0≤C)
    (hζrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (c : ℝ) (hc : c<1/2) :
    ∀ᶠ N in atTop,
      Integrable (fun ω=>W.singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) L (W.entryTuple N ω)) μ ∧
      ‖∫ ω,W.singleHigherCumulantTuple P p hP (ζ N) (hζ N) (l.map (S N)) L (W.entryTuple N ω) ∂μ‖≤(N:ℝ)^(-c) := by
  obtain ⟨A,hA,s,hgrowth⟩ := W.singleHigherCumulantTuple_uniform_growth P p hP ζ hζ S l L C K B r
    hC hK hBnonneg hKentries hB hshift hζrough hrough
  have hmeas (N : ℕ) := (W.continuous_singleHigherCumulantTuple (N:=N) P p hP (ζ N) (hζ N) (l.map (S N)) L).measurable
  have hm := W.tuple_observable_second_moment
    (fun N=>W.singleHigherCumulantTuple (N:=N) P p hP (ζ N) (hζ N) (l.map (S N)) L) hmeas A s hA hgrowth
  have hsd := W.singleHigherCumulantTuple_stochasticallyDominated P p hP ζ hζ S l L K B
    hK hBnonneg hKentries hB hshift M hM hMsd hζG hG
  apply hsd.norm_integral_rate_one (C:=A^2*(((k:ℝ)+1)^(2*s)*(1+(k:ℝ)*W.entryMomentConstant (2*s))))
    (b:=((2*(3*s+1):ℕ):ℝ)) _ _ hc
  · have hh := W.entryMomentConstant_nonneg (2*s)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact ⟨(hmeas N).comp (W.measurable_entryTuple N),(hm N (by omega)).1,
      by simpa only [Real.rpow_natCast] using (hm N (by omega)).2⟩

/-- The finite higher-cumulant sum commutes with expectation because each
actual mixed derivative has proved integrability. -/
theorem integral_singleHigherCumulantTuple [IsProbabilityMeasure μ]
    {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d)) (L : ℕ)
    (hζrough : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hrough : ∀ S∈l,NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹)) :
    (∫ ω,W.singleHigherCumulantTuple P p hP ζ hζ l L (W.entryTuple N ω) ∂μ)=
      ∑ v : EntryIndex k N × Bool,∑ q∈cumulantNonlinearOrders L,
        W.entryCumulantCoefficient N v.1 v.2 q*∫ ω,
          singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω) ∂μ := by
  have hi (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
      Integrable (fun ω=>W.entryCumulantCoefficient N v.1 v.2 q*
        singleEntryProductDerivative P p hP ζ hζ l v q (W.entryTuple N ω)) μ :=
    (integrable_singleEntryProductDerivative P p hP ζ hζ l μ (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hζrough hrough v q).const_mul _
  unfold singleHigherCumulantTuple
  rw [integral_finset_sum _ (fun v _=>integrable_finset_sum _ (fun q _=>hi v q))]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_finset_sum _ (fun q _=>hi v q)]
  apply Finset.sum_congr rfl
  intro q _
  exact integral_const_mul _ _

end WignerInput
end PolynomialWigner
