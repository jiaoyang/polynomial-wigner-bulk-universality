import PolynomialWigner.MicroscopicReciprocalCounts
import PolynomialWigner.MicroscopicParameterGeometry

/-! Uniform bounded microscopic parameter families satisfy the denominator
budget of Proposition 4.2 directly from the original scalar count event. -/
noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner

/-- The complete microscopic/reference reciprocal budget, derived from
counts at radii at least N⁻¹ and a polynomial spectral diameter. -/
theorem microscopicReciprocalPair_stochasticallyDominated_of_counts
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (x : (N : ℕ) → Ω → Fin N → ℝ) (E σ R m : ℝ)
    (hσ : 0<σ) (hR : 0≤R) (hm : 0<m) (w : ℕ → ℂ)
    (hw : ∀ᶠ N in atTop, ‖w N‖≤R ∧ m≤|(w N).im|)
    (B : ℕ) (Count : ℕ → Ω → ℝ) (hCount : StochasticallyDominated μ Count (fun _ => 1))
    (G : ℕ → Set Ω)
    (hG : ∀ D : ℝ, 0<D → ∀ᶠ N in atTop, μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hdiam : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ i, |x N ω i-E|≤(N:ℝ)^B)
    (hcount : ∀ᶠ N in atTop, ∀ ω∈G N, ∀ v, 1/(N:ℝ)≤v →
      particleCount (x N ω) (E-v) (E+v)≤(N:ℝ)*|Count N ω| * v) :
    StochasticallyDominated μ
      (fun N ω => normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))+
        normalizedReciprocalSum (x N ω) ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I))
      (fun _ => 1) := by
  have hz : StochasticallyDominated μ
      (fun N ω => normalizedReciprocalSum (x N ω) (spectralParameter N E σ (w N))) (fun _ => 1) := by
    apply normalizedReciprocalSum_stochasticallyDominated_of_counts x E
      (fun N => spectralParameter N E σ (w N)) (fun N => 2*(R/σ+1)/(N:ℝ))
      B 1 (2*(R+σ)/m) (by norm_num) (by positivity) Count hCount G hG _ hdiam hcount
    filter_upwards [hw,eventually_ge_atTop 1] with N hwN hN
    exact microscopic_parameter_count_geometry N hN E σ R m hσ hR hm (w N) hwN.1 hwN.2
  have hr : StochasticallyDominated μ
      (fun N ω => normalizedReciprocalSum (x N ω) ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I))
      (fun _ => 1) := by
    apply normalizedReciprocalSum_stochasticallyDominated_of_counts x E
      (fun N => (E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun N => 2*(N:ℝ)^(-(5:ℝ)/6))
      B 1 2 (by norm_num) (by norm_num) Count hCount G hG _ hdiam hcount
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact comparison_parameter_count_geometry N hN E
  exact hz.add_one_scale hr

end PolynomialWigner
