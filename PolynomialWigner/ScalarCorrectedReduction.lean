import PolynomialWigner.ScalarLoopCorrection
import PolynomialWigner.ScalarCorrectionStochastic

/-! The actual diagonal-variance terms can be kept inside the scalar loop
equation. Their N⁻¹ errors are smaller than the N⁻¹/⁶ contraction errors. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem scalar_loop_corrected_error_stochasticallyDominated {n : ℕ} (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (w : ℕ → ℂ) (aux : ℕ → Fin n → ℂ) (c : ℂ)
    (Q T DQ : ℕ → Ω → ℂ) (I DI : Fin n → ℕ → Ω → ℂ)
    (hQ : StochasticallyDominated μ (fun N ω =>
      ‖Q N ω-c*(microscopicResolvent (x N ω) center (w N)^2+1)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)))
    (hT : β=.one → StochasticallyDominated μ (fun N ω =>
      ‖T N ω-c*resolventDerivative (x N ω) (w N)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)))
    (hI : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖I j N ω-c*(2/β.value)*interaction (x N ω) (w N) (aux N j)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)))
    (hDQ : StochasticallyDominated μ (fun N ω => ‖DQ N ω‖) (fun N => (N:ℝ)^(-1:ℝ)))
    (hDI : ∀ j,StochasticallyDominated μ (fun N ω => ‖DI j N ω‖) (fun N => (N:ℝ)^(-1:ℝ)))
    (hs : ∀ j, StochasticallyDominated μ (fun N ω =>
      ‖microscopicResolvent (x N ω) center (aux N j)‖) (fun _ => 1)) :
    StochasticallyDominated μ (fun N ω =>
      ‖scalarLoopExpression β (Q N ω+DQ N ω) (T N ω) (fun j => I j N ω+DI j N ω)
        (fun j => microscopicResolvent (x N ω) center (aux N j))-
          c*loopIntegrand β (x N ω) center (w N) (aux N)‖)
      (fun N => (N:ℝ)^(-(1:ℝ)/6)) := by
  apply scalar_loop_error_stochasticallyDominated_real_transpose β x center w aux c
    (fun N ω => Q N ω+DQ N ω) T (fun j N ω => I j N ω+DI j N ω)
    (fun N => (N:ℝ)^(-(1:ℝ)/6)) hQ.1
  · have hh := hQ.complex_norm_add (hDQ.rpow_scale_mono (b:= -(1:ℝ)/6) (by norm_num))
    simpa only [sub_add_eq_add_sub] using hh
  · exact hT
  · intro j
    have hh := (hI j).complex_norm_add ((hDI j).rpow_scale_mono (b:= -(1:ℝ)/6) (by norm_num))
    simpa only [sub_add_eq_add_sub] using hh
  · exact hs

namespace WignerInput
variable {k : ℕ} {β : Beta} (W : WignerInput k β Ω μ)

/-- The true finite-N scalar observable has the error claimed in Proposition
4.8. Both diagonal-variance corrections are derived from entry domination. -/
theorem corrected_scalar_error_stochasticallyDominated {d n : ℕ}
    (P : Pencil k d) (ζ : ℕ → ℂ) (σ : ℂ) (S : ℕ → Fin n → SingleResolventTraceData d)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (w : ℕ → ℂ) (aux : ℕ → Fin n → ℂ) (c : ℂ)
    (hvalue : ∀ᶠ N in atTop,∀ω j,(S N j).matrixValue P (fun r=>W.X N r ω)=
      microscopicResolvent (x N ω) center (aux N j))
    (hQ : StochasticallyDominated μ (fun N ω=>
      ‖quadraticDefect (d+1) (P.constant (ζ N)) (varianceMap P.K)
        (physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (ζ N) (fun r=>W.X N r ω)))-
        c*(microscopicResolvent (x N ω) center (w N)^2+1)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hT : β=.one → StochasticallyDominated μ (fun N ω=>
      ‖P.scalarTransposeContraction (P.physicalResolvent (ζ N) (fun r=>W.X N r ω))-
        c*resolventDerivative (x N ω) (w N)‖) (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hI : ∀j,StochasticallyDominated μ (fun N ω=>
      ‖P.scalarInteraction β σ (P.physicalResolvent (ζ N) (fun r=>W.X N r ω))
        (P.physicalResolvent (S N j).z (fun r=>W.X N r ω))-
        c*(2/β.value)*interaction (x N ω) (w N) (aux N j)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)))
    (hs : ∀j,StochasticallyDominated μ
      (fun N ω=>‖microscopicResolvent (x N ω) center (aux N j)‖) (fun _=>1))
    (M : ℕ → Ω → ℝ) (hMnonneg : ∀N ω,0≤M N ω)
    (hM : StochasticallyDominated μ M (fun _=>1))
    (hG : ∀ᶠ N in atTop,∀ω i j,‖((P.evaluate (ζ N) (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω)
    (hH : ∀ᶠ N in atTop,∀ω s i j,‖((P.evaluate (S N s).z (fun r=>W.X N r ω))⁻¹) i j‖≤M N ω) :
    StochasticallyDominated μ (fun N ω=>
      ‖W.correctedScalarLoopExpression P (ζ N) σ (S N) (fun r=>W.X N r ω)-
        c*loopIntegrand β (x N ω) center (w N) (aux N)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  let G := fun N ω=>P.physicalResolvent (ζ N) (fun r=>W.X N r ω)
  let H := fun s N ω=>P.physicalResolvent (S N s).z (fun r=>W.X N r ω)
  let C := ∑r,∑a,∑b,‖P.K r a b‖
  have hC : 0≤C := Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>norm_nonneg _)))
  have hK (r : Fin k) : (∑a,∑b,‖P.K r a b‖)≤C :=
    Finset.single_le_sum (fun r _=>Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>norm_nonneg _))) (Finset.mem_univ r)
  have hg : ∀ᶠ N in atTop,∀ω i j a b,‖G N ω i j a b‖≤M N ω := by
    filter_upwards [hG] with N hN
    intro ω i j a b
    exact hN ω (a,i) (b,j)
  have hq := W.scalarDiagonalCorrection_stochasticallyDominated P C hC hK G M hMnonneg hM
    (by filter_upwards [hg] with N hN; exact fun ω i a b=>hN ω i i a b)
  have hi (s : Fin n) := W.scalarInteractionDiagonalCorrection_stochasticallyDominated P σ C hC hK
    G (H s) M hMnonneg hM hg (by
      filter_upwards [hH] with N hN
      exact fun ω i j a b=>hN ω s (a,i) (b,j))
  have he := scalar_loop_corrected_error_stochasticallyDominated β x center w aux c
    (fun N ω=>quadraticDefect (d+1) (P.constant (ζ N)) (varianceMap P.K) (physicalBlockMean (N:ℂ)⁻¹ (G N ω)))
    (fun N ω=>P.scalarTransposeContraction (G N ω))
    (fun N ω=>W.scalarDiagonalCorrection P (G N ω))
    (fun s N ω=>P.scalarInteraction β σ (G N ω) (H s N ω))
    (fun s N ω=>W.scalarInteractionDiagonalCorrection P σ (G N ω) (H s N ω))
    hQ hT hI hq hi hs
  apply he.mono _ (Eventually.of_forall (fun _=>le_rfl))
  filter_upwards [hvalue] with N hN
  intro ω
  simp only [W.correctedScalarLoopExpression_eq_shifted]
  simp only [hN ω,G,H]
  exact le_rfl

end WignerInput
end PolynomialWigner
