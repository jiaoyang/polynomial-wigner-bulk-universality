import PolynomialWigner.SchurBranchBounds
import PolynomialWigner.DysonContinuation

/-! Continuation using source control only on the small branch. This is the
form needed when Ward estimates themselves depend on the bootstrap bound. -/
noncomputable section
open scoped BigOperators
open Set
namespace PolynomialWigner

 theorem branch_bound_on_preconnected {T : Type*} [TopologicalSpace T] {s : Set T}
    (hs : IsPreconnected s) (f : T→ℝ) (hf : ContinuousOn f s)
    (a r : ℝ) (har : a<r)
    (hbound : ∀t∈s,f t≤r→f t≤a)
    {t₀ : T} (ht₀ : t₀∈s) (hinit : f t₀<r) :
    ∀t∈s,f t≤a := by
  have hsmall : ∀t∈s,f t<r := by
    intro t ht
    by_contra hn
    have hc := hs.intermediate_value ht₀ ht hf
      (show r∈Icc (f t₀) (f t) from ⟨hinit.le,le_of_not_gt hn⟩)
    obtain ⟨u,hu,he⟩ := hc
    have hb := hbound u hu he.le
    rw [he] at hb
    exact (not_le_of_gt har) hb
  intro t ht
  exact hbound t ht (hsmall t ht).le

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

/-- Starting at the proved high-height mean branch, actual local source
estimates valid on that branch propagate it through the entire spectral path. -/
theorem Pencil.actual_mean_branch_continuation (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L)
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r)
    (s : Set ℂ) (hs : IsPreconnected s) (hoff : ∀z∈s,z.im≠0)
    (hMcont : ContinuousOn D.M s)
    (C m e r : ℝ) (hC : 0≤C) (hm : 0≤m) (he : 0≤e)
    (hM : ∀z∈s,‖D.M z‖≤m)
    (hStable : ∀z∈s,StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hsource : ∀z∈s,‖L.resolventMean z X-D.M z‖≤r→
      ∀i,‖L.schurDysonError z X i‖≤e)
    (hdiagRadius : (d+1:ℝ)^2*m*(‖L.varianceCLM‖*r+e)≤1/2)
    (hstableRadius : (C*(d+1:ℝ)^2*m*‖L.varianceCLM‖)*r≤1/2)
    (hgain : 4*C*(d+1:ℝ)^2*m^2*e<r)
    {z₀ : ℂ} (hz₀ : z₀∈s) (hinit : ‖L.resolventMean z₀ X-D.M z₀‖<r) :
    ∀z∈s,‖L.resolventMean z X-D.M z‖≤4*C*(d+1:ℝ)^2*m^2*e := by
  have hg : ContinuousOn (fun z=>L.resolventMean z X) s := by
    intro z hz
    exact (L.continuousAt_resolventMean_spectral hL X hX z (hoff z hz)).continuousWithinAt
  apply branch_bound_on_preconnected hs (fun z=>‖L.resolventMean z X-D.M z‖)
    ((hg.sub hMcont).norm) _ r hgain _ hz₀ hinit
  intro z hz hb
  have hdiag : (d+1:ℝ)^2*‖D.M z‖*
      (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+e)≤1/2 := by
    apply le_trans _ hdiagRadius
    gcongr
    · exact hM z hz
  have hstable : (C*(d+1:ℝ)^2*‖D.M z‖*‖L.varianceCLM‖)*
      ‖L.resolventMean z X-D.M z‖≤1/2 := by
    apply le_trans _ hstableRadius
    gcongr
    · exact hM z hz
  apply (L.actual_mean_branch_source_bound hL D z (hoff z hz) X hX C e hC he
    (hStable z hz) (hsource z hz hb) hdiag hstable).trans
  gcongr
  exact hM z hz

end PolynomialWigner
