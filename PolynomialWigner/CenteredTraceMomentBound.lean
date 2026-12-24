import PolynomialWigner.CenteredTraceExpansion
import PolynomialWigner.CenteredWalkSupport

/-! All even centered trace moments from actual Wigner independence and the
proved count of nonisolated singleton-free multiwalk diagrams. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem centered_trace_even_moment_le {N n : ℕ} (hN : 0<N)
    (c : Fin n→Fin k) (q : ℕ) :
    (∫ω,‖Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ‖^(2*q) ∂μ)≤
      ((N:ℝ)^(q*(n+1))*(q*(n+1):ℝ)^(2*q*(n+1))) *
      (2*(W.entryMomentBase (2*q*n)*(Real.sqrt N)⁻¹)^n)^(2*q) := by
  classical
  let F (w : Fin (2*q)→Fin (n+1)→Fin N) : ℂ :=
    if ∀a,w a 0=w a (Fin.last n) then
      ∫ω,W.centeredColoredWalkProduct c w (evenMomentMarksTwice q) ω ∂μ else 0
  let B : ℝ := (2*(W.entryMomentBase (2*q*n)*(Real.sqrt N)⁻¹)^n)^(2*q)
  have hbase : 0≤W.entryMomentBase (2*q*n) := zero_le_one.trans (W.entryMomentBase_ge_one _)
  have hB : 0≤B := by dsimp [B]; positivity
  have hF (w) : ‖F w‖≤B := by
    dsimp only [F]
    split_ifs
    · exact W.norm_integral_centeredColoredWalkProduct_le hN c w _
    · simpa only [norm_zero] using hB
  have hz (w) (hw : w∉goodCenteredWalks N q n) : F w=0 := by
    dsimp only [F]
    split_ifs
    · exact W.integral_centeredColoredWalkProduct_zero_of_bad c w _ hw
    · rfl
  have he : ((∫ω,‖Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
      ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ‖^(2*q) ∂μ):ℝ)=
      ((∑w : Fin (2*q)→Fin (n+1)→Fin N,F w).re) := by
    have hec : (((∫ω,‖Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) ω))-
        ∫x,Matrix.trace (matrixWordProduct (fun j=>W.X N (c j) x)) ∂μ‖^(2*q) ∂μ):ℝ):ℂ)=
        ∑w : Fin (2*q)→Fin (n+1)→Fin N,F w := by
      rw [←integral_complex_ofReal]
      simp_rw [W.centered_trace_even_pow_eq_walk_sum]
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro w _
        dsimp only [F]
        split_ifs <;> simp
      · intro w _
        split_ifs
        · exact W.centeredColoredWalkProduct_integrable c w _
        · exact integrable_zero _ _ _
    exact congrArg Complex.re hec
  rw [he]
  have hs : (∑w : Fin (2*q)→Fin (n+1)→Fin N,F w)=∑w∈goodCenteredWalks N q n,F w := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro w _ hw
    exact hz w hw
  rw [hs]
  calc
    _ ≤ ‖∑w∈goodCenteredWalks N q n,F w‖ := Complex.re_le_norm _
    _ ≤ ∑w∈goodCenteredWalks N q n,‖F w‖ := norm_sum_le _ _
    _ ≤ ∑w∈goodCenteredWalks N q n,B := Finset.sum_le_sum (fun w _=>hF w)
    _ = ((goodCenteredWalks N q n).card:ℝ)*B := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((N:ℝ)^(q*(n+1))*(q*(n+1):ℝ)^(2*q*(n+1)))*B := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast card_goodCenteredWalks_le hN q n

end WignerInput
end PolynomialWigner
