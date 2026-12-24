import PolynomialWigner.StochasticOverlapRandomLift
import PolynomialWigner.NormalizedSpectralWeights

/-! The mesoscopic overlap theorem and the scalar reciprocal estimate imply
the normalized contraction asymptotics uniformly over compact off-real
parameter sequences. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

 theorem normalizedOverlapContraction_stochasticallyDominated_random_lift
    (K : Fin k → Matrix α α ℂ) (P : Matrix α α ℂ) (a₀ : α)
    (x : (N : ℕ) → Ω → Fin N → ℝ)
    (V : (N : ℕ) → Ω → Matrix (α×Fin N) (Fin N) ℂ)
    (b : Fin k → ℝ) (v : ℕ → Ω → ℝ) (E σ R m : ℝ)
    (hb : ∀r,0≤b r) (hv : ∀N ω,0≤v N ω)
    (hvSD : StochasticallyDominated μ v (fun _=>1)) (hσ : 0<σ) (hR : 0≤R) (hm : 0<m)
    (hK : ∀r,L2ActionBound (K r) (b r))
    (reverse : Bool) (q : ℕ) (hq : q=1 ∨ q=2) (w z : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop,‖w N‖≤R ∧ m≤|(w N).im|)
    (hz : ∀ᶠ N in atTop,‖z N‖≤R ∧ m≤|(z N).im|)
    (hδ : StochasticallyDominated μ
      (fun N ω=>(mesoscopicOverlapMaximum (fun i=>x N ω i-E)
        ((N:ℝ)^(-(2:ℝ)/3)) (V N ω) P a₀ : ℝ)) (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hwrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _=>1))
    (hzrecip : StochasticallyDominated μ
      (fun N ω=>normalizedReciprocalSum (x N ω) (spectralParameter N E σ (z N))) (fun _=>1))
    (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hV : ∀ᶠ N in atTop,∀ω∈G N,L2ActionBound (V N ω) (v N ω)) :
    StochasticallyDominated μ (fun N ω=>
      ‖weightedSpectralKernel (overlapContractionCoefficient K (V N ω) reverse)
          (normalizedSpectralWeight (x N ω) E σ (w N) 1)
          (normalizedSpectralWeight (x N ω) E σ (z N) q)-
        (Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2)*
          (∑i,normalizedSpectralWeight (x N ω) E σ (w N) 1 i*
            normalizedSpectralWeight (x N ω) E σ (z N) q i)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  refine overlapContraction_stochasticallyDominated_random_lift K P a₀ (fun N ω i=>x N ω i-E)
    (fun N=>(N:ℝ)^(-(2:ℝ)/3)) V b v (σ/m) 4 hb hv hvSD (by positivity) (by norm_num) hK
    reverse (fun N ω=>normalizedSpectralWeight (x N ω) E σ (w N) 1)
    (fun N ω=>normalizedSpectralWeight (x N ω) E σ (z N) q) hδ ?_ ?_ G hG hV ?_ ?_ ?_
  · simpa using normalizedSpectralWeight_sum_stochasticallyDominated x E σ m hσ hm w
      (hw.mono fun _ h=>h.2) hwrecip 0
  · rcases hq with rfl|rfl
    · simpa using normalizedSpectralWeight_sum_stochasticallyDominated x E σ m hσ hm z
        (hz.mono fun _ h=>h.2) hzrecip 0
    · simpa using normalizedSpectralWeight_sum_stochasticallyDominated x E σ m hσ hm z
        (hz.mono fun _ h=>h.2) hzrecip 1
  · filter_upwards [normalizedSpectralWeight_uniform_bound x E σ m hσ hm w (hw.mono fun _ h=>h.2)] with N hN
    intro ω hω i
    exact hN ω i
  · filter_upwards [normalizedSpectralWeight_first_tail x E σ R hσ hR w (hw.mono fun _ h=>h.1)] with N hN
    intro ω hω i hi
    exact hN ω i hi
  · rcases hq with rfl|rfl
    · filter_upwards [normalizedSpectralWeight_first_tail x E σ R hσ hR z (hz.mono fun _ h=>h.1)] with N hN
      intro ω hω i hi
      exact hN ω i hi
    · filter_upwards [normalizedSpectralWeight_second_tail x E σ R hσ hR z (hz.mono fun _ h=>h.1)] with N hN
      intro ω hω i hi
      exact hN ω i hi

end PolynomialWigner
