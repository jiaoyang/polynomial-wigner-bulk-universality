import PolynomialWigner.EntrywiseSchurImprovement
import PolynomialWigner.ResolventSpectralNet
import PolynomialWigner.SpectralGridDescent

/-! Descent for the actual entrywise Dyson deviation on a finite spectral
rectangle. Only grid points require the probabilistic source bounds. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem Pencil.entrywiseDysonError_spectral_step (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P)
    (X : Fin k→Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0)
    (B K : ℝ) (hB : 0≤B) (hK : 0≤K)
    (hGz : ∀i j,‖P.physicalResolvent z X i j‖≤B)
    (hGw : ∀i j,‖P.physicalResolvent w X i j‖≤B)
    (hM : ‖D.M z-D.M w‖≤K*‖z-w‖) :
    P.entrywiseDysonError D z X≤P.entrywiseDysonError D w X+((N:ℝ)*B^2+K)*‖z-w‖ := by
  apply (P.entrywiseDysonError_le_iff D z X (by
    have h := P.entrywiseDysonError_nonneg D w X
    positivity)).mpr
  intro i j
  have hd := P.physicalResolvent_spectral_norm_sub_le hP X hX z w hz hw B B hB hB hGz hGw i j
  have he := P.entry_error_le D w X i j
  by_cases hij : i=j
  · subst j
    simp only [ite_true] at he ⊢
    have heq : P.physicalResolvent z X i i-D.M z=
        (P.physicalResolvent z X i i-P.physicalResolvent w X i i)+
        (P.physicalResolvent w X i i-D.M w)+(D.M w-D.M z) := by abel
    rw [heq]
    have ht := (norm_add_le
      ((P.physicalResolvent z X i i-P.physicalResolvent w X i i)+(P.physicalResolvent w X i i-D.M w))
      (D.M w-D.M z)).trans (add_le_add_right (norm_add_le _ _) _)
    rw [norm_sub_rev (D.M w)] at ht
    nlinarith
  · simp only [hij,ite_false,sub_zero] at he ⊢
    have ht := norm_add_le (P.physicalResolvent z X i j-P.physicalResolvent w X i j)
      (P.physicalResolvent w X i j)
    rw [sub_add_cancel] at ht
    nlinarith [mul_nonneg hK (norm_nonneg (z-w))]

namespace WignerInput
variable {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- The original resolvent, its physical Dyson solution, and actual independent
row sources satisfy the complete deterministic descent implication. -/
theorem entrywiseDysonError_rectangle_descent (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p) (D : DysonData P) (ω : Ω)
    (a b t H : ℝ) (hab : a≤b) (ht : 0<t) (htH : t≤H)
    (mgrid ngrid : ℕ) (hmg : 0<mgrid) (hng : 0<ngrid)
    (C m r e l B K : ℝ) (hC : 0≤C) (hm : 0≤m) (hr : 0≤r)
    (he : 0≤e) (hl : 0≤l) (hB : 0≤B) (hK : 0≤K)
    (hM : ∀z∈spectralRectangle a b t H,‖D.M z‖≤m)
    (hStable : ∀z∈spectralRectangle a b t H,
      StableWithBound (P.stability (D.M z) (D.M z)) C)
    (hMLip : ∀z∈spectralRectangle a b t H,∀w∈spectralRectangle a b t H,
      ‖D.M z-D.M w‖≤K*‖z-w‖)
    (hG : ∀z∈spectralRectangle a b t H,∀i j,
      ‖P.physicalResolvent z (fun r=>W.X (N+1) r ω) i j‖≤B)
    (hinit : ∀i : Fin (mgrid+1),P.entrywiseDysonError D
      ((affineMesh a b mgrid i:ℂ)+(H:ℂ)*Complex.I) (fun r=>W.X (N+1) r ω)≤r)
    (hsmall : (C*(d+1:ℝ)^2*m*‖P.varianceCLM‖)*r≤1/2)
    (hsource : ∀j : Fin (mgrid+1) × Fin (ngrid+1),
      P.entrywiseDysonError D (spectralGridPoint a b t H mgrid ngrid j) (fun r=>W.X (N+1) r ω)≤r →
      ∀i,‖P.schurDysonError (spectralGridPoint a b t H mgrid ngrid j) (fun r=>W.X (N+1) r ω) i‖≤e)
    (hlinear : ∀j : Fin (mgrid+1) × Fin (ngrid+1),
      P.entrywiseDysonError D (spectralGridPoint a b t H mgrid ngrid j) (fun r=>W.X (N+1) r ω)≤r →
      ∀(i : Fin (N+1)) (q : Fin N),‖W.minorLinearSource P (spectralGridPoint a b t H mgrid ngrid j) i q ω‖≤l)
    (hgap : max ((d+1:ℝ)^2*m*(m+r)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
        ((d+1:ℝ)*(m+r)*l)+(((N+1:ℕ):ℝ)*B^2+K)*((H-t)/(ngrid:ℝ))≤r) :
    ∀z∈spectralRectangle a b t H,P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)≤
      max ((d+1:ℝ)^2*m*(m+r)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
        ((d+1:ℝ)*(m+r)*l)+(((N+1:ℕ):ℝ)*B^2+K)*((b-a)/(mgrid:ℝ)+(H-t)/(ngrid:ℝ)) := by
  have hoff : ∀z∈spectralRectangle a b t H,z.im≠0 := by
    intro z hz
    exact (ht.trans_le hz.2.1).ne'
  have h := spectralRectangle_branch_descent
    (ι:=Unit) (fun z _=>P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)) hab htH hmg hng
    r (max ((d+1:ℝ)^2*m*(m+r)*(‖P.varianceCLM‖*(2*C*(d+1:ℝ)^2*m*e*(m+r))+e))
      ((d+1:ℝ)*(m+r)*l)) ((((N+1:ℕ):ℝ)*B^2)+K) (by positivity)
    (fun i _=>hinit i) (fun z hz w hw _=>P.entrywiseDysonError_spectral_step hP D _
      (fun r=>W.hermitian _ r ω) z w (hoff z hz) (hoff w hw) B K hB hK
      (hG z hz) (hG w hw) (hMLip z hz w hw)) ?_ hgap
  · exact fun z hz=>h z hz ()
  · intro j hj _
    have hz := spectralGridPoint_mem hab htH hmg hng j
    exact W.entrywise_error_source_bound P hP D _ (hoff _ hz) ω C m r e l hC hm hr he hl
      (hM _ hz) (hStable _ hz) (hj ()) hsmall (hsource j (hj ())) (hlinear j (hj ()))

end WignerInput
end PolynomialWigner
