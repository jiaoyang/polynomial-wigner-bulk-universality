import PolynomialWigner.SharpSchurSourceScales

/-! The true Wigner resolvent attains the square-root entrywise scale after
one source improvement on the already-proved weak branch. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

 theorem entrywise_squareRoot_bound_on_branch (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E η : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hnη : 1≤((N+1:ℕ):ℝ)*η) (ω : Ω)
    (C m r Q A : ℝ) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (hr1 : r≤1) (hQ0 : 0≤Q) (hA : 1≤A)
    (hM : ‖D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤m)
    (hQ : ‖(D.M ((E:ℂ)+(η:ℂ)*Complex.I))⁻¹‖≤Q)
    (hStable : StableWithBound (P.stability (D.M ((E:ℂ)+(η:ℂ)*Complex.I))
      (D.M ((E:ℂ)+(η:ℂ)*Complex.I))) C)
    (hbranch : P.entrywiseDysonError D ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω)≤r)
    (hInvSmall : (d+1:ℝ)^2*r*Q≤1/2)
    (hStableSmall : (C*(d+1:ℝ)^2*m*‖P.varianceCLM‖)*r≤1/2)
    (hcon : W.SchurConcentrationAt (N:=N) P ((E:ℂ)+(η:ℂ)*Complex.I) A ω)
    (S : P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hSD : L2ActionBound S.D.conjTranspose A) (hSV : L2ActionBound S.V A)
    (T : (i : Fin (N+1))→P.SchurRepresentation (inputMinor (fun r=>W.X (N+1) r ω) i))
    (hTD : ∀i,L2ActionBound (T i).D.conjTranspose A) (hTV : ∀i,L2ActionBound (T i).V A) :
    P.entrywiseDysonError D ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω)≤
      P.sharpEntrywiseConstant C m Q*A^2/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt η) := by
  have hA0 := zero_le_one.trans hA
  obtain ⟨hsource,hlinear⟩ := W.schur_sources_uniform_on_branch P hP D E η η hη le_rfl ω
    m r Q A hm hr hr1 hQ0 hA0 hM hQ hbranch hInvSmall hcon S hSD hSV T hTD hTV
  have hbound := W.entrywise_error_source_bound P hP D _ (by simpa using hη.ne') ω C m r
    (P.branchDysonScale ((N+1:ℕ):ℝ) η m Q A) (P.branchLinearScale ((N+1:ℕ):ℝ) η m A)
    hC hm hr (P.branchDysonScale_nonneg (by positivity) hη.le hm hQ0 hA0)
    (P.branchLinearScale_nonneg hA0) hM hStable hbranch hStableSmall hsource hlinear
  exact hbound.trans (P.branchErrorScale_le_squareRoot (by positivity) hη hη1 hnη hC hm hr hr1 hQ0 hA)

end WignerInput
end PolynomialWigner
