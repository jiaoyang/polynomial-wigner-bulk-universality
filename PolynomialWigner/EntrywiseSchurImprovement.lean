import PolynomialWigner.EntrywiseDysonBranch

/-! Entrywise improvement for the original Wigner resolvent, including the
initialization step from averaged branch selection. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
namespace WignerInput
variable (W : WignerInput k β Ω μ)

 theorem entrywise_error_source_bound (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0) (ω : Ω)
    (C m r e l : ℝ) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (he : 0≤e) (hl : 0≤l)
    (hM : ‖D.M z‖≤m)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hbranch : L.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤r)
    (hsmall : (C*(d+1:ℝ)^2*m*‖L.varianceCLM‖)*r≤1/2)
    (hsource : ∀i,‖L.schurDysonError z (fun r=>W.X (N+1) r ω) i‖≤e)
    (hlinear : ∀(i : Fin (N+1)) (j : Fin N),‖W.minorLinearSource L z i j ω‖≤l) :
    L.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤
      max ((d+1:ℝ)^2*m*(m+r)*(‖L.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
        ((d+1:ℝ)*(m+r)*l) := by
  apply L.entrywise_error_source_bound hL D z hz _ (fun r=>W.hermitian _ r ω)
    C m r e l hC hm hr he hl hM hStable hbranch hsmall hsource
  intro i j hij
  obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
  apply (W.physicalResolvent_offDiagonal_norm_le L hL z hz i j' ω).trans
  have hd : ‖L.physicalResolvent z (fun r=>W.X (N+1) r ω) i i-D.M z‖≤r :=
    (show ‖L.physicalResolvent z (fun r=>W.X (N+1) r ω) i i-D.M z‖≤
      L.entrywiseDysonError D z (fun r=>W.X (N+1) r ω) from by
        simpa only [ite_true] using L.entry_error_le D z (fun r=>W.X (N+1) r ω) i i).trans hbranch
  have hg : ‖L.physicalResolvent z (fun r=>W.X (N+1) r ω) i i‖≤m+r := by
    have ht := norm_add_le (D.M z) (L.physicalResolvent z (fun r=>W.X (N+1) r ω) i i-D.M z)
    simp only [add_sub_cancel] at ht
    linarith
  gcongr
  exact hlinear i j'

/-- Averaged initialization is sufficient: the true Schur identities and
small independent row sources initialize every diagonal and off-diagonal
entry, with a quantitative error that tends to zero with those sources. -/
theorem entrywise_initialization_of_mean_branch (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0) (ω : Ω)
    (C m r e l : ℝ) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (he : 0≤e) (hl : 0≤l)
    (hM : ‖D.M z‖≤m)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hbranch : ‖L.resolventMean z (fun r=>W.X (N+1) r ω)-D.M z‖≤r)
    (hdiagSmall : (d+1:ℝ)^2*m*(‖L.varianceCLM‖*r+e)≤1/2)
    (hstableSmall : (C*(d+1:ℝ)^2*m*‖L.varianceCLM‖)*r≤1/2)
    (hsource : ∀i,‖L.schurDysonError z (fun r=>W.X (N+1) r ω) i‖≤e)
    (hlinear : ∀(i : Fin (N+1)) (j : Fin N),‖W.minorLinearSource L z i j ω‖≤l) :
    L.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤
      max (2*(d+1:ℝ)^2*m^2*(‖L.varianceCLM‖*(4*C*(d+1:ℝ)^2*m^2*e)+e))
        (2*(d+1:ℝ)*m*l) := by
  let X := fun r=>W.X (N+1) r ω
  have hX : ∀r,(X r).conjTranspose=X r := fun r=>W.hermitian _ r ω
  have hds : (d+1:ℝ)^2*‖D.M z‖*(‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+e)≤1/2 := by
    apply le_trans _ hdiagSmall
    gcongr
  have hss : (C*(d+1:ℝ)^2*‖D.M z‖*‖L.varianceCLM‖)*‖L.resolventMean z X-D.M z‖≤1/2 := by
    apply le_trans _ hstableSmall
    gcongr
  have hmean : ‖L.resolventMean z X-D.M z‖≤4*C*(d+1:ℝ)^2*m^2*e := by
    apply (L.actual_mean_branch_source_bound hL D z hz X hX C e hC he
      hStable hsource hds hss).trans
    gcongr
  have hg (i) := L.actual_diagonal_bound_on_mean_branch hL D z hz X hX i
    ((mul_le_mul_of_nonneg_left (add_le_add_left (hsource i) _) (by positivity)).trans hds)
  apply (L.entrywiseDysonError_le_iff D z X (by positivity)).mpr
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    apply le_trans _ (le_max_left _ _)
    apply (hg i).2.trans
    gcongr
    exact hsource i
  · simp only [hij,ite_false,sub_zero]
    apply le_trans _ (le_max_right _ _)
    obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    apply (W.physicalResolvent_offDiagonal_norm_le L hL z hz i j' ω).trans
    calc
      _ ≤ (d+1:ℝ)*(2*m)*l := by
        gcongr
        · exact (hg i).1.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
        · exact hlinear i j'
      _ = _ := by ring

end WignerInput
end PolynomialWigner
