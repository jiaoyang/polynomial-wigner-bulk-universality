import PolynomialWigner.LeadingWalkColorCount
import PolynomialWigner.FallingFactorialLimit

/-! Actual convergence of normalized mixed Wigner trace expectations to the
finite count of compatible noncrossing pairings, proved from the Wigner input. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem tendsto_normalized_integral_coloredTrace_pairing {m : ℕ}
    (c : Fin (2*m) → Fin k) :
    Tendsto (fun N : ℕ=>(N:ℂ)⁻¹*
      (∫ω,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω)) ∂μ))
      atTop (nhds (Fintype.card {P : NoncrossingPairing (2*m) // ∀i,c (P.mate i)=c i}:ℂ)) := by
  classical
  let C : ℂ := Fintype.card {P : NoncrossingPairing (2*m) // ∀i,c (P.mate i)=c i}
  let a : ℕ→ℂ := fun N=>(matchedLeadingWalks N c).card/(N:ℂ)^(m+1)
  have ha : Tendsto a atTop (nhds C) := by
    have h := (tendsto_normalized_descFactorial_complex (m+1)).mul_const C
    simp only [one_mul] at h
    convert h using 1
    funext N
    dsimp only [a,C]
    rw [card_matchedLeadingWalks,Nat.cast_mul]
    exact mul_div_right_comm _ _ _
  have hi : Tendsto (fun N : ℕ=>(N:ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun N : ℕ=>(N:ℂ)⁻¹*
      (∫ω,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω)) ∂μ)-a N)
      atTop (nhds 0) := by
    apply squeeze_zero_norm' _ (by
      simpa only [mul_zero] using hi.const_mul
        ((m:ℝ)^(2*m+1)*W.entryMomentBase (2*m)^(2*m)))
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact W.norm_normalized_coloredTrace_sub_matching_count_le hN c
  convert hd.add ha using 1 <;> simp only [sub_add_cancel,zero_add,C]

end WignerInput
end PolynomialWigner
