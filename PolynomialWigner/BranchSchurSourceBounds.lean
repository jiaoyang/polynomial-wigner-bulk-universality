import PolynomialWigner.RoughSchurSourceBounds
import PolynomialWigner.EntrywiseSchurImprovement
import PolynomialWigner.SchurDiagonalInverse
import PolynomialWigner.SchurAllHeightWard

/-! Ward-scale bounds for the actual local sources on the entrywise branch.
Minor diagonal and Schur inverse bounds are proved from that same branch. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem entrywise_branch_diagonal_bounds (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0) (ω : Ω)
    (m r Q : ℝ) (hr : 0≤r) (hM : ‖D.M z‖≤m) (hQ : ‖(D.M z)⁻¹‖≤Q)
    (hbranch : L.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤r)
    (hsmall : (d+1:ℝ)^2*r*Q≤1/2) :
    (∀i,‖L.physicalResolvent z (fun r=>W.X (N+1) r ω) i i‖≤m+r) ∧
    (∀(i : Fin (N+1)) (j : Fin N),
      ‖L.physicalResolvent z (inputMinor (fun r=>W.X (N+1) r ω) i) j j‖≤m+2*r) ∧
    (∀i,‖L.actualSchurComplement z (fun r=>W.X (N+1) r ω) i‖≤2*Q) := by
  let X := fun r=>W.X (N+1) r ω
  have hX : ∀r,(X r).conjTranspose=X r := fun r=>W.hermitian _ r ω
  have hd (i) : ‖L.physicalResolvent z X i i-D.M z‖≤r :=
    (show ‖L.physicalResolvent z X i i-D.M z‖≤L.entrywiseDysonError D z X from by
      simpa only [ite_true] using L.entry_error_le D z X i i).trans hbranch
  have ho (i j) (hij : i≠j) : ‖L.physicalResolvent z X i j‖≤r := by
    have h := (L.entry_error_le D z X i j).trans hbranch
    simpa only [hij,ite_false,sub_zero] using h
  have hs : (d+1:ℝ)^2*r*‖(D.M z)⁻¹‖≤1/2 :=
    (mul_le_mul_of_nonneg_left hQ (mul_nonneg (sq_nonneg _) hr)).trans hsmall
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := norm_add_le (D.M z) (L.physicalResolvent z X i i-D.M z)
    simp only [add_sub_cancel] at h
    linarith [hd i]
  · intro i j
    apply (L.minor_diagonal_bound_of_full_close hL D z hz X hX r hr hd ho hs i j).trans
    have hx : 2*(d+1:ℝ)^2*‖(D.M z)⁻¹‖*r^2≤r := by
      nlinarith [mul_le_mul_of_nonneg_right hs hr]
    linarith
  · intro i
    apply (L.actualSchurComplement_norm_of_diagonal_close hL D z hz X hX i
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _))
        (norm_nonneg _)).trans hs)).trans
    exact mul_le_mul_of_nonneg_left hQ (by norm_num)

/-- Genuine source bounds, conditional on the branch only through already
proved full/minor diagonal estimates. -/
theorem schur_sources_on_entrywise_branch (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (E η : ℝ) (hη : 0<η) (ω : Ω)
    (m r Q a v u : ℝ) (hm : 0≤m) (hr : 0≤r) (hQ0 : 0≤Q) (hu : 0≤u)
    (hM : ‖D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤m)
    (hQ : ‖(D.M ((E:ℂ)+(η:ℂ)*Complex.I))⁻¹‖≤Q)
    (hbranch : L.entrywiseDysonError D ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω)≤r)
    (hsmall : (d+1:ℝ)^2*r*Q≤1/2)
    (hcon : W.SchurConcentrationAt (N:=N) L ((E:ℂ)+(η:ℂ)*Complex.I) u ω)
    (S : L.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D.conjTranspose a) (hSV : L2ActionBound S.V v)
    (T : (i : Fin (N+1))→L.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D.conjTranspose a) (hTV : ∀i,L2ActionBound (T i).V v) :
    (∀i,‖L.schurDysonError ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω) i‖≤
      u/Real.sqrt ((N+1:ℕ):ℝ)+
      u*Real.sqrt (L.schurCoefficientEnergyConstant*((N:ℝ)*(d+1:ℝ)*(2*a^2+2*v^2*(m+2*r)/η)))/((N+1:ℕ):ℝ)+
      ‖L.varianceCLM‖*(((N+1:ℕ):ℝ)⁻¹)*
        (m+r+(d+1:ℝ)^3*(2*Q)*(2*a^2+2*v^2*(m+r)/η))) ∧
    (∀(i : Fin (N+1)) (j : Fin N),‖W.minorLinearSource L ((E:ℂ)+(η:ℂ)*Complex.I) i j ω‖≤
      u*Real.sqrt ((∑r,entryEnergy (L.K r))*((d+1:ℝ)*(2*a^2+2*v^2*(m+2*r)/η)))/Real.sqrt ((N+1:ℕ):ℝ)) := by
  let z : ℂ := (E:ℂ)+(η:ℂ)*Complex.I
  have hz : z.im≠0 := by simpa [z] using hη.ne'
  obtain ⟨hdiag,hminor,hSchur⟩ := W.entrywise_branch_diagonal_bounds L hL D z hz ω
    m r Q hr hM hQ hbranch hsmall
  refine ⟨?_,?_⟩
  · intro i
    have hqu : ‖W.minorSelfEnergyFluctuation L z i ω‖≤
        u*Real.sqrt (L.schurCoefficientEnergyConstant*((N:ℝ)*(d+1:ℝ)*(2*a^2+2*v^2*(m+2*r)/η)))/((N+1:ℕ):ℝ) := by
      apply (Matrix.norm_le_iff (by positivity)).mpr
      intro α γ
      apply (hcon.2.1 i α γ).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hu
      exact Real.sqrt_le_sqrt ((T i).quadratic_coefficient_energy_of_entrywise_diagonal_allHeight
        E η a v (m+2*r) hη (hTD i) (hTV i) (hminor i) α γ)
    have ht := L.trace_removal_bound_of_entrywise_diagonal_allHeight hL _
      (fun r=>W.hermitian _ r ω) S E η a v (m+r) (2*Q) hη (by positivity) (by positivity)
      hSD hSV hdiag i (hSchur i)
    change ‖L.resolventMean z (fun r=>W.X (N+1) r ω)-W.minorResolventMean L z i ω‖≤_ at ht
    rw [norm_sub_rev] at ht
    have hh := add_le_add (add_le_add (hcon.diagonal_bound W hu i) hqu)
      (mul_le_mul_of_nonneg_left ht (norm_nonneg L.varianceCLM))
    exact (W.schurDysonError_norm_le L z i ω).trans (hh.trans_eq (by ring))
  · intro i j
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro α γ
    apply (hcon.2.2 i j α γ).trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hu
    exact Real.sqrt_le_sqrt ((T i).linear_coefficient_energy_of_entrywise_diagonal_allHeight
      E η a v (m+2*r) hη (hTD i) (hTV i) (hminor i) j α γ)

end WignerInput
end PolynomialWigner
