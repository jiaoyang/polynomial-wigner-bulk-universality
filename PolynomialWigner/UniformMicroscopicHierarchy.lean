import PolynomialWigner.ActualMicroscopicHierarchy

/-! Compact-uniform assembly of Proposition 4.8 from the actual scalar
estimates. The estimates refer to the genuine pencil and particle spectrum. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The five previously proved resolvent estimates used by the scalar
expectation argument. No moment, cumulant, or hierarchy statement is a field. -/
structure MicroscopicScalarEstimates {k d : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    {p : NCPolynomial k} (P : Pencil k d) (L : SpectralRealization W p)
    (E σ U : ℝ) (c₀ : ℂ) : Prop where
  single : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
    StochasticallyDominated μ
      (fun N ω=>‖(P.evaluate (guardedSpectralParameter N E σ (v N)) (fun r=>W.X N r ω))⁻¹‖)
      (fun _=>1)
  scalar : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
    StochasticallyDominated μ
      (fun N ω=>‖microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (v N)‖) (fun _=>1)
  quadratic : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
    StochasticallyDominated μ (fun N ω=>
      ‖quadraticDefect (d+1) (P.constant (guardedSpectralParameter N E σ (v N))) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (guardedSpectralParameter N E σ (v N))
          (fun r=>W.X N r ω)))-
        c₀*(microscopicResolvent (scaledParticles L E σ N ω) (U/σ) (v N)^2+1)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6))
  transpose : β=.one →∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v : ℕ → K,
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction (P.physicalResolvent (guardedSpectralParameter N E σ (v N))
        (fun r=>W.X N r ω))-c₀*resolventDerivative (scaledParticles L E σ N ω) (v N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6))
  interaction : ∀K : Set ℂ,IsCompact K → (∀w∈K,w.im≠0) →∀v z : ℕ → K,
    StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β (σ:ℂ)
        (P.physicalResolvent (guardedSpectralParameter N E σ (v N)) (fun r=>W.X N r ω))
        (P.physicalResolvent (guardedSpectralParameter N E σ (z N)) (fun r=>W.X N r ω))-
        c₀*(2/β.value)*PolynomialWigner.interaction (scaledParticles L E σ N ω) (v N) (z N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6))

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem approximateHierarchy_of_actual_scalar_estimates {d : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (P : Pencil k d) (D : DysonData P)
    (A : MinimalDeterministicData p hp P D) (L : SpectralRealization W p)
    (E σ U : ℝ) (hσ : σ≠0) (c₀ : ℂ) (hc₀ : c₀≠0)
    (hK₀real : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hKreal : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (h : MicroscopicScalarEstimates W P L E σ U c₀) :
    ApproximateHierarchy μ β (scaledParticles L E σ) (U/σ) := by
  classical
  intro n K hK hoff c _ hc
  refine ⟨2*‖c₀‖⁻¹,by positivity,?_⟩
  by_cases hKn : K.Nonempty
  · letI : Nonempty K := ⟨⟨hKn.choose,hKn.choose_spec⟩⟩
    have hseq (v : ℕ → K × (Fin n → K)) :=
      W.microscopic_loop_expectation_rate p hp P D A L E σ U hσ c₀ hc₀ hK₀real hKreal
        K hK hoff v
        (fun s=>by
          cases s with
          | none => exact h.single K hK hoff (fun N=>(v N).1)
          | some j => exact h.single K hK hoff (fun N=>(v N).2 j))
        (fun j=>h.scalar K hK hoff (fun N=>(v N).2 j))
        (h.quadratic K hK hoff (fun N=>(v N).1))
        (fun hβ=>h.transpose hβ K hK hoff (fun N=>(v N).1))
        (fun j=>h.interaction K hK hoff (fun N=>(v N).1) (fun N=>(v N).2 j)) c hc
    have hu := eventually_forall_of_all_sequences
      (fun N (v : K × (Fin n → K))=>
        ‖∫ω,loopIntegrand β (scaledParticles L E σ N ω) (U/σ) v.1 (fun j=>v.2 j) ∂μ‖≤
          (2*‖c₀‖⁻¹)*(N:ℝ)^(-c)) hseq
    filter_upwards [hu] with N hN
    intro w hw aux haux
    exact hN (⟨w,hw⟩,fun j=>⟨aux j,haux j⟩)
  · exact Eventually.of_forall (fun N w hw=>False.elim (hKn ⟨w,hw⟩))

end WignerInput
end PolynomialWigner
