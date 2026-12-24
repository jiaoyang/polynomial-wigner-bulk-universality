import PolynomialWigner.SchurGridConcentration
import PolynomialWigner.SchurOperatorEnergies

/-! Actual rough Schur sources on the proved concentration event. Rough
operator bounds suffice; neither entrywise closeness nor a local law is assumed. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem minorResolventMean_norm_of_action (L : Pencil k d) (z : ℂ) (ω : Ω)
    (B : ℝ) (hB : 0≤B) (i : Fin (N+1))
    (hG : L2ActionBound (L.evaluate z (inputMinor (fun r=>W.X (N+1) r ω) i))⁻¹ B) :
    ‖W.minorResolventMean L z i ω‖≤B := by
  rw [minorResolventMean,norm_smul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (((N+1:ℕ):ℝ)⁻¹)*∑_j : Fin N,B :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun j _=>physicalBlocks_norm_le_of_action _ B hB hG j j))) (by positivity)
    _ = ((N:ℝ)/((N+1:ℕ):ℝ))*B := by simp; ring
    _ ≤ B := by
      have hn : (N:ℝ)/((N+1:ℕ):ℝ)≤1 := (div_le_one (by positivity)).mpr (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hB

 theorem SchurConcentrationAt.diagonal_bound {L : Pencil k d} {z : ℂ} {u : ℝ} {ω : Ω}
    (h : W.SchurConcentrationAt (N:=N) L z u ω) (hu : 0≤u) (i : Fin (N+1)) :
    ‖L.physicalRandomPart (fun r=>W.X (N+1) r ω) i i‖≤u/Real.sqrt ((N+1:ℕ):ℝ) :=
  (Matrix.norm_le_iff (by positivity)).mpr (h.1 i)

 theorem SchurConcentrationAt.quadratic_bound_of_action {L : Pencil k d} {z : ℂ} {u : ℝ} {ω : Ω}
    (h : W.SchurConcentrationAt (N:=N) L z u ω) (hu : 0≤u)
    (B : ℝ) (hB : 0≤B) (i : Fin (N+1))
    (hG : L2ActionBound (L.evaluate z (inputMinor (fun r=>W.X (N+1) r ω) i))⁻¹ B) :
    ‖W.minorSelfEnergyFluctuation L z i ω‖≤
      u*Real.sqrt (L.schurCoefficientEnergyConstant*((N:ℝ)*(d+1:ℝ)*B^2))/((N+1:ℕ):ℝ) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro α γ
  apply (h.2.1 i α γ).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hu
  apply Real.sqrt_le_sqrt
  exact L.quadratic_coefficient_energy_of_action z _ B (hG.conjTranspose hB) α γ

 theorem SchurConcentrationAt.linear_bound_of_action {L : Pencil k d} {z : ℂ} {u : ℝ} {ω : Ω}
    (h : W.SchurConcentrationAt (N:=N) L z u ω) (hu : 0≤u)
    (B : ℝ) (i : Fin (N+1))
    (hG : L2ActionBound (L.evaluate z (inputMinor (fun r=>W.X (N+1) r ω) i))⁻¹ B)
    (j : Fin N) :
    ‖W.minorLinearSource L z i j ω‖≤
      u*Real.sqrt ((∑r,entryEnergy (L.K r))*((d+1:ℝ)*B^2))/Real.sqrt ((N+1:ℕ):ℝ) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro α γ
  apply (h.2.2 i j α γ).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hu
  exact Real.sqrt_le_sqrt (L.linear_coefficient_energy_of_action z _ B hG j α γ)

/-- The true Schur complement is bounded using the bounded minor operator and
its actual quadratic fluctuation; no inverse-closeness hypothesis is needed. -/
theorem actualSchurComplement_bound_of_minor (L : Pencil k d) (z : ℂ) (ω : Ω)
    (B e q : ℝ) (hB : 0≤B) (i : Fin (N+1))
    (hG : L2ActionBound (L.evaluate z (inputMinor (fun r=>W.X (N+1) r ω) i))⁻¹ B)
    (he : ‖L.physicalRandomPart (fun r=>W.X (N+1) r ω) i i‖≤e)
    (hq : ‖W.minorSelfEnergyFluctuation L z i ω‖≤q) :
    ‖L.actualSchurComplement z (fun r=>W.X (N+1) r ω) i‖≤
      ‖L.constant z‖+e+q+‖L.varianceCLM‖*B := by
  have hv : L.variance (W.minorResolventMean L z i ω)=
      (((N+1:ℕ):ℂ)⁻¹) • L.variance (∑j,L.physicalResolvent z
        (inputMinor (fun r=>W.X (N+1) r ω) i) j j) := by
    change (varianceMap L.K) (_ • _)=_
    rw [map_smul]
    rfl
  have heq : L.actualSchurComplement z (fun r=>W.X (N+1) r ω) i=
      L.constant z-L.physicalRandomPart (fun r=>W.X (N+1) r ω) i i-
        W.minorSelfEnergyFluctuation L z i ω-L.variance (W.minorResolventMean L z i ω) := by
    rw [hv]
    unfold Pencil.actualSchurComplement minorSelfEnergyFluctuation
    abel
  rw [heq]
  apply (norm_sub_le _ _).trans
  apply add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add_left he _)) hq))
  exact (L.varianceCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (W.minorResolventMean_norm_of_action L z ω B hB i hG) (norm_nonneg _))

/-- All three local Dyson-error terms have explicit rough bounds on the
actual concentration event and actual full/minor operator event. -/
theorem schurDysonError_rough_bound (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (z : ℂ) (hz : z.im≠0) (ω : Ω)
    (B e q : ℝ) (hB : 0≤B) (he : 0≤e) (hq : 0≤q)
    (hG : L2ActionBound (L.evaluate z (fun r=>W.X (N+1) r ω))⁻¹ B)
    (i : Fin (N+1))
    (hQ : L2ActionBound (L.evaluate z (inputMinor (fun r=>W.X (N+1) r ω) i))⁻¹ B)
    (hdi : ‖L.physicalRandomPart (fun r=>W.X (N+1) r ω) i i‖≤e)
    (hqu : ‖W.minorSelfEnergyFluctuation L z i ω‖≤q) :
    ‖L.schurDysonError z (fun r=>W.X (N+1) r ω) i‖≤e+q+
      ‖L.varianceCLM‖*(((N+1:ℕ):ℝ)⁻¹)*
        (B+(d+1:ℝ)^3*(‖L.constant z‖+e+q+‖L.varianceCLM‖*B)*B^2) := by
  apply (W.schurDysonError_norm_le L z i ω).trans
  have ht := L.trace_removal_bound_of_action hL z hz _ (fun r=>W.hermitian _ r ω)
    B (‖L.constant z‖+e+q+‖L.varianceCLM‖*B) hB (by positivity) hG i
    (W.actualSchurComplement_bound_of_minor L z ω B e q hB i hQ hdi hqu)
  change ‖L.resolventMean z (fun r=>W.X (N+1) r ω)-W.minorResolventMean L z i ω‖≤_ at ht
  rw [norm_sub_rev] at ht
  have h := add_le_add (add_le_add hdi hqu) (mul_le_mul_of_nonneg_left ht (norm_nonneg L.varianceCLM))
  exact h.trans_eq (by ring)

end WignerInput
end PolynomialWigner
