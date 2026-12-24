import PolynomialWigner.GenericActualMicroscopicHierarchy
import PolynomialWigner.UniformMicroscopicHierarchy

/-! Compact-uniform hierarchy assembly without any minimality assumption. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem generic_approximateHierarchy_of_actual_scalar_estimates {d : ℕ}
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (P : Pencil k d) (D : DysonData P)
    (A : GenericDeterministicData p hp P D) (L : SpectralRealization W p)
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
      W.generic_microscopic_loop_expectation_rate p hp P D A L E σ U hσ c₀ hc₀ hK₀real hKreal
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
