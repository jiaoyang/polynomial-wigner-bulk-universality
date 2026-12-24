import PolynomialWigner.OverlapWindowContractions
import PolynomialWigner.StochasticContractionBudget

/-! Proposition 4.7's spectral-window probability step, applied to the
actual overlap coefficients rather than separately assumed channel bounds. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1600000
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

 theorem overlapContraction_stochasticallyDominated_random_lift
    (K : Fin k → Matrix α α ℂ) (P : Matrix α α ℂ) (a₀ : α)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (η : ℕ → ℝ)
    (V : (N : ℕ) → Ω → Matrix (α×Fin N) (Fin N) ℂ)
    (b : Fin k → ℝ) (v : ℕ → Ω → ℝ) (M Ct : ℝ) (hb : ∀r,0≤b r) (hv : ∀N ω,0≤v N ω)
    (hvSD : StochasticallyDominated μ v (fun _=>1)) (hM : 0≤M) (hCt : 0≤Ct)
    (hK : ∀r,L2ActionBound (K r) (b r))
    (reverse : Bool) (f g : (N : ℕ) → Ω → Fin N → ℂ)
    (hδ : StochasticallyDominated μ
      (fun N ω=>(mesoscopicOverlapMaximum (x N ω) (η N) (V N ω) P a₀ : ℝ))
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hf : StochasticallyDominated μ (fun N ω=>∑i,‖f N ω i‖) (fun _=>1))
    (hg : StochasticallyDominated μ (fun N ω=>∑i,‖g N ω i‖) (fun _=>1))
    (G : ℕ → Set Ω)
    (hG : ∀D : ℝ,0<D → ∀ᶠ N in atTop,μ (G N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-D)))
    (hV : ∀ᶠ N in atTop,∀ω∈G N,L2ActionBound (V N ω) (v N ω))
    (hfmax : ∀ᶠ N in atTop,∀ω∈G N,∀i,‖f N ω i‖≤M)
    (hftail : ∀ᶠ N in atTop,∀ω∈G N,∀i,η N < |x N ω i| → ‖f N ω i‖≤Ct*(N:ℝ)^(-(1:ℝ)/3))
    (hgtail : ∀ᶠ N in atTop,∀ω∈G N,∀i,η N < |x N ω i| → ‖g N ω i‖≤Ct*(N:ℝ)^(-(1:ℝ)/3)) :
    StochasticallyDominated μ (fun N ω=>
      ‖weightedSpectralKernel (overlapContractionCoefficient K (V N ω) reverse) (f N ω) (g N ω)-
        (Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2)*(∑i,f N ω i*g N ω i)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let δ := fun N ω=>(mesoscopicOverlapMaximum (x N ω) (η N) (V N ω) P a₀ : ℝ)
  let Af := fun N ω=>∑i,‖f N ω i‖
  let Ag := fun N ω=>∑i,‖g N ω i‖
  let Diag := fun N ω=>∑i,‖f N ω i‖*‖g N ω i‖
  let c₀ := Matrix.trace (varianceMap K P*P)/(P a₀ a₀)^2
  let C := fun N ω=>(∑r,b r^2)*(Fintype.card α:ℝ)*(v N ω)^4
  let Cp := 2*‖(P a₀ a₀)⁻¹ • P‖
  have hδunit : StochasticallyDominated μ δ (fun _=>1) := by
    simpa only [Real.rpow_zero] using hδ.rpow_scale_mono (b:=0) (by norm_num)
  have hdiag : StochasticallyDominated μ Diag (fun _=>1) := by
    apply (hg.const_mul M).mono_on_good_event G hG _ (Eventually.of_forall fun _=>le_rfl)
    filter_upwards [hfmax] with N hN
    intro ω hω
    dsimp [Diag]
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (mul_nonneg hM (by positivity))]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hN ω hω i) (norm_nonneg _)
  have hfirst := (hδ.mul_unit_rpow (hδunit.add_one_scale (stochasticallyDominated_const (μ:=μ) Cp))).mul_unit_rpow hdiag
  have hfirst' := hfirst.const_mul (varianceTraceBound K)
  have hsecond := ((hδ.mul_unit_rpow hδunit).mul_unit_rpow hf).mul_unit_rpow hg
  have hsecond' := hsecond.const_mul (varianceTraceBound K)
  have hC : StochasticallyDominated μ C (fun _=>1) := by
    simpa only [one_pow] using (hvSD.pow 4).const_mul ((∑r,b r^2)*(Fintype.card α:ℝ))
  have hthird := ((stochasticallyDominated_nat_rpow (μ:=μ) (-(1:ℝ)/3)).rpow_scale_mono
    (b:= -(1:ℝ)/6) (by norm_num)).mul_unit_rpow (hf.add_one_scale hg)
  have hthird' := (hthird.mul_unit_rpow (hC.add_one_scale (stochasticallyDominated_const (μ:=μ) ‖c₀‖))).const_mul Ct
  have htotal := (hfirst'.add_same_scale hsecond').add_same_scale hthird'
  apply htotal.mono_on_good_event G hG _ (Eventually.of_forall fun _=>le_rfl)
  filter_upwards [hV,hftail,hgtail] with N hVN hfN hgN
  intro ω hω
  have hh := overlapContractionCoefficient_window_bound K (x N ω) (η N) (V N ω) P a₀ b (v N ω) hb (hv N ω) hK
    (hVN ω hω) reverse (f N ω) (g N ω) (Ct*(N:ℝ)^(-(1:ℝ)/3)) (Ct*(N:ℝ)^(-(1:ℝ)/3))
    (by positivity) (by positivity) (hfN ω hω) (hgN ω hω)
  rw [abs_of_nonneg (norm_nonneg _)]
  apply hh.trans
  apply le_abs_self _ |>.trans' ?_
  dsimp [δ,Af,Ag,Diag,C,Cp,c₀]
  ring_nf
  rfl

end PolynomialWigner
