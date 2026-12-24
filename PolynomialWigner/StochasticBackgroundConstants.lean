import PolynomialWigner.NormalizedSchurContractions
import PolynomialWigner.StochasticContractionBudget

/-! The explicit Schur background constants have unit stochastic scale
under unit-scale lift and background bounds. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

 theorem StochasticallyDominated.mul_one_scale {A B : ℕ → Ω → ℝ}
    (hA : StochasticallyDominated μ A (fun _=>1))
    (hB : StochasticallyDominated μ B (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>A N ω*B N ω) (fun _=>1) := by
  simpa only [mul_one] using hA.mul hB

 theorem StochasticallyDominated.sqrt_one_scale {A : ℕ → Ω → ℝ}
    (hA : StochasticallyDominated μ A (fun _=>1)) (hpos : ∀N ω,0≤A N ω) :
    StochasticallyDominated μ (fun N ω=>Real.sqrt (A N ω)) (fun _=>1) := by
  apply stochasticallyDominated_of_sq_le_budget _ A (fun _=>1) 1
    (Eventually.of_forall fun _=>zero_lt_one) hA
  exact Eventually.of_forall fun N ω=>by
    simpa only [one_pow,one_mul,Real.sq_sqrt (hpos N ω)] using le_abs_self (A N ω)

 theorem partialTransposeBound_stochasticallyDominated (α : Type*) [Fintype α]
    {a : ℕ → Ω → ℝ} (ha : StochasticallyDominated μ a (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>partialTransposeBound α (a N ω)) (fun _=>1) := by
  have hh : StochasticallyDominated μ (fun N ω=>(Fintype.card α:ℝ)^3*(a N ω)^2) (fun _=>1) := by
    simpa only [one_pow] using (ha.pow 2).const_mul ((Fintype.card α:ℝ)^3)
  exact StochasticallyDominated.sqrt_one_scale hh (fun N ω=>by positivity)

 theorem internalTraceBound_stochasticallyDominated {α : Type*} [Fintype α]
    (K : Matrix α α ℂ) {a : ℕ → Ω → ℝ} (ha : StochasticallyDominated μ a (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>internalTraceBound K (a N ω)) (fun _=>1) := by
  have hs : StochasticallyDominated μ (fun N ω=>∑i,∑j,(‖K i j‖*a N ω)^2) (fun _=>1) := by
    apply stochasticallyDominated_finite_sum_unit
    intro i
    apply stochasticallyDominated_finite_sum_unit
    intro j
    simpa only [one_pow] using (ha.const_mul ‖K i j‖).pow 2
  exact StochasticallyDominated.sqrt_one_scale (hs.const_mul ((Fintype.card α:ℝ)^2)) (fun N ω=>by positivity)

namespace Pencil
variable {k d : ℕ} (P : Pencil k d)
 theorem transposeBackgroundConstant_stochasticallyDominated (b : Fin k → ℝ)
    {a v : ℕ → Ω → ℝ} (ha : StochasticallyDominated μ a (fun _=>1))
    (hv : StochasticallyDominated μ v (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>P.transposeBackgroundConstant (a N ω) (v N ω) b) (fun _=>1) := by
  have hg := partialTransposeBound_stochasticallyDominated (Fin (d+1)) ha
  have hv2 : StochasticallyDominated μ (fun N ω=>(v N ω)^2) (fun _=>1) := by
    simpa only [one_pow] using hv.pow 2
  have h1 := (StochasticallyDominated.mul_one_scale hg ha).const_mul (((d+1:ℕ):ℝ)*(∑r,b r^2))
  have h2 := (StochasticallyDominated.mul_one_scale hg hv2).const_mul (2*(∑r,b r^2))
  convert h1.add_one_scale h2 using 1
  funext N ω
  dsimp [transposeBackgroundConstant]
  ring

 theorem interactionBackgroundConstant_stochasticallyDominated (β : Beta) (σ : ℝ) (b : Fin k → ℝ)
    {a v : ℕ → Ω → ℝ} (ha : StochasticallyDominated μ a (fun _=>1))
    (hv : StochasticallyDominated μ v (fun _=>1)) :
    StochasticallyDominated μ (fun N ω=>P.interactionBackgroundConstant β σ (a N ω) (v N ω) b) (fun _=>1) := by
  have hv2 : StochasticallyDominated μ (fun N ω=>(v N ω)^2) (fun _=>1) := by
    simpa only [one_pow] using hv.pow 2
  apply StochasticallyDominated.const_mul
  apply stochasticallyDominated_finite_sum_unit
  intro r
  have hh := StochasticallyDominated.mul_one_scale
    ((internalTraceBound_stochasticallyDominated (P.K r) ha).const_mul (b r)) hv2
  simpa only [mul_comm (b r)] using hh

end Pencil
end PolynomialWigner

/- Canonical namespace aliases for imported-type extension methods. -/
namespace BourgadeHuang
export PolynomialWigner (
  StochasticallyDominated.mul_one_scale
  StochasticallyDominated.sqrt_one_scale)
end BourgadeHuang
