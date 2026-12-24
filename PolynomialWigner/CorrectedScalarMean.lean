import PolynomialWigner.ScalarMeanContraction

/-! The actual corrected scalar loop has vanishing expectation, with the
true cumulant remainder and all observable integrability discharged. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

theorem corrected_scalar_loop_mean_rate [IsProbabilityMeasure μ]
    {d n : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℕ → ℂ) (hζ : ∀ N,(ζ N).im≠0) (σ : ℂ) (S : ℕ → Fin n → SingleResolventTraceData d)
    (hK₀real : β=.one → ∀i j,star (P.K₀ i j)=P.K₀ i j)
    (hKreal : β=.one → ∀r i j,star (P.K r i j)=P.K r i j)
    (hSB : ∀N j,(S N j).B=distinguished d) (hscale : ∀N j,(S N j).scale=σ⁻¹)
    (C K B : ℝ) (r : ℕ) (hC : 0≤C) (hK : 0≤K) (hBnonneg : 0≤B)
    (hKentries : ∀ r i j,‖P.K r i j‖≤K)
    (hB : ∀ N i,‖(S N i).scale‖*(∑ a,∑ b,‖(S N i).B a b‖)≤B)
    (hshift : ∀ N i,‖(S N i).shift‖≤B)
    (hζrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) i j,
      ‖((P.evaluate (ζ N) (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (hrough : ∀ N,0<N →∀ (z : EntryIndex k N → ℂ) s i j,
      ‖((P.evaluate (S N s).z (hermitianMatricesFromEntries z))⁻¹) i j‖≤C*((N:ℝ)*entryNormEnvelope z)^r)
    (M : ℕ → Ω → ℝ) (hM : ∀ N ω,0≤M N ω) (hMm : ∀ N,Measurable (M N))
    (hMsd : StochasticallyDominated μ M (fun _=>1))
    (hζG : ∀ N,0<N →∀ ω i j,‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (hG : ∀ N,0<N →∀ ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (c : ℝ) (hc : c<1/2) :
    ∀ᶠ N in atTop,
      Integrable (fun ω=>W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)) μ ∧
      ‖∫ω,W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω) ∂μ‖≤(N:ℝ)^(-c) := by
  have hb := W.actual_scalar_loop_mean_rate P p hP ζ hζ S (List.ofFn (fun j : Fin n=>j))
    C K B r hC hK hBnonneg hKentries hB hshift hζrough hrough M hM hMm hMsd hζG hG c hc
  filter_upwards [hb,eventually_ge_atTop 1] with N hbN hN
  have hNpos : 0<N := by omega
  have hζR := normPolynomialBound_of_entry_bound _ C r hC (hζrough N hNpos)
  have hSR (j : Fin n) : NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ=>(P.evaluate (S N j).z (hermitianMatricesFromEntries z))⁻¹) :=
    normPolynomialBound_of_entry_bound _ C r hC (fun z a b=>hrough N hNpos z j a b)
  refine ⟨W.integrable_correctedScalarLoopExpression P p hP hNpos hK₀real hKreal
    (ζ N) σ (hζ N) (S N) (hSB N) (hscale N) hζR hSR,?_⟩
  rw [←W.actualScalarLoopMean_eq_integral_corrected P p hP hNpos hK₀real hKreal
    (ζ N) σ (hζ N) (S N) (hSB N) (hscale N) hζR hSR]
  simpa only [List.map_ofFn,Function.comp_def] using hbN

end WignerInput
end PolynomialWigner
