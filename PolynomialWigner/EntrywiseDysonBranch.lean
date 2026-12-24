import PolynomialWigner.DysonBranchContinuation

/-! A continuous entrywise bootstrap norm and the actual source-to-error
improvement on its small branch. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

def Pencil.entrywiseDysonError (L : Pencil k d) (D : DysonData L) (z : ℂ)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖fun i j=>L.physicalResolvent z X i j-(if i=j then D.M z else 0)‖

 theorem Pencil.entrywiseDysonError_nonneg (L : Pencil k d) (D : DysonData L)
    (z : ℂ) (X : Fin k→Matrix (Fin N) (Fin N) ℂ) : 0≤L.entrywiseDysonError D z X := norm_nonneg _

 theorem Pencil.entry_error_le (L : Pencil k d) (D : DysonData L)
    (z : ℂ) (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖L.physicalResolvent z X i j-(if i=j then D.M z else 0)‖≤L.entrywiseDysonError D z X :=
  (norm_le_pi_norm (fun j=>L.physicalResolvent z X i j-(if i=j then D.M z else 0)) j).trans
    (norm_le_pi_norm (fun i j=>L.physicalResolvent z X i j-(if i=j then D.M z else 0)) i)

 theorem Pencil.entrywiseDysonError_le_iff (L : Pencil k d) (D : DysonData L)
    (z : ℂ) (X : Fin k→Matrix (Fin N) (Fin N) ℂ) {r : ℝ} (hr : 0≤r) :
    L.entrywiseDysonError D z X≤r ↔
      ∀i j,‖L.physicalResolvent z X i j-(if i=j then D.M z else 0)‖≤r := by
  exact Matrix.norm_le_iff hr

 theorem Pencil.mean_error_le_entrywise (L : Pencil k d) (D : DysonData L)
    (z : ℂ) (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ) :
    ‖L.resolventMean z X-D.M z‖≤L.entrywiseDysonError D z X := by
  have he : L.resolventMean z X-D.M z=
      blockVectorMean (fun i=>L.physicalResolvent z X i i-D.M z) := by
    change blockVectorMean (fun i=>L.physicalResolvent z X i i)-D.M z=_
    symm
    calc
      _ = blockVectorMean (fun i=>L.physicalResolvent z X i i)-blockVectorMean (fun _ : Fin (N+1)=>D.M z) :=
        blockVectorMean_sub _ _
      _ = _ := by rw [blockVectorMean_const]
  rw [he]
  apply (norm_blockVectorMean_le _).trans
  apply (pi_norm_le_iff_of_nonneg (L.entrywiseDysonError_nonneg D z X)).mpr
  intro i
  simpa only [ite_true] using L.entry_error_le D z X i i

 theorem Pencil.continuousOn_entrywiseDysonError (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (s : Set ℂ) (hoff : ∀z∈s,z.im≠0) (hM : ContinuousOn D.M s) :
    ContinuousOn (fun z=>L.entrywiseDysonError D z X) s := by
  have hg : ContinuousOn (fun z=>L.physicalResolvent z X) s := by
    intro z hz
    exact (L.continuousAt_physicalResolvent_spectral hL X hX z (hoff z hz)).continuousWithinAt
  have hm : ContinuousOn (fun z=>fun i j : Fin N=>if i=j then D.M z else 0) s := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    by_cases h : i=j <;> simp only [h,↓reduceIte]
    · exact hM
    · exact continuousOn_const
  exact (hg.sub hm).norm

/-- Full entrywise improvement from actual Schur sources, conditional only on
the entrywise bootstrap branch and the verified stability bound. -/
theorem Pencil.entrywise_error_source_bound (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (C m r e l : ℝ) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r) (he : 0≤e) (hl : 0≤l)
    (hM : ‖D.M z‖≤m)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hbranch : L.entrywiseDysonError D z X≤r)
    (hsmall : (C*(d+1:ℝ)^2*m*‖L.varianceCLM‖)*r≤1/2)
    (hsource : ∀i,‖L.schurDysonError z X i‖≤e)
    (hoff : ∀i j,i≠j→‖L.physicalResolvent z X i j‖≤(d+1:ℝ)*(m+r)*l) :
    L.entrywiseDysonError D z X≤
      max ((d+1:ℝ)^2*m*(m+r)*(‖L.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
        ((d+1:ℝ)*(m+r)*l) := by
  have hdiag (i) : ‖L.physicalResolvent z X i i‖≤m+r := by
    have hd : ‖L.physicalResolvent z X i i-D.M z‖≤r :=
      (show ‖L.physicalResolvent z X i i-D.M z‖≤L.entrywiseDysonError D z X from
        by simpa only [ite_true] using L.entry_error_le D z X i i).trans hbranch
    have ht := norm_add_le (D.M z) (L.physicalResolvent z X i i-D.M z)
    simp only [add_sub_cancel] at ht
    linarith
  have hmean : ‖L.resolventMean z X-D.M z‖≤r := (L.mean_error_le_entrywise D z X).trans hbranch
  have hs : (C*(d+1:ℝ)^2*‖D.M z‖*‖L.varianceCLM‖)*‖L.resolventMean z X-D.M z‖≤1/2 := by
    apply le_trans _ hsmall
    gcongr
  have hmean' : ‖L.resolventMean z X-D.M z‖≤2*C*(d+1:ℝ)^2*m*e*(m+r) := by
    apply (L.actual_resolventMean_source_bound hL D z hz X hX C e (m+r) hC he (by positivity)
      hStable hsource hdiag hs).trans
    gcongr
  apply (L.entrywiseDysonError_le_iff D z X (by positivity)).mpr
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    apply le_trans _ (le_max_left _ _)
    apply (L.actual_diagonal_deviation_norm_le hL D z hz X hX i).trans
    gcongr
    · exact hdiag i
    · exact hsource i
  · simp only [hij,ite_false,sub_zero]
    exact (hoff i j hij).trans (le_max_right _ _)

end PolynomialWigner
