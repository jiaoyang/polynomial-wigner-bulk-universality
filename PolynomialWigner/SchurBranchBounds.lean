import PolynomialWigner.SchurBootstrapBounds

/-! The actual diagonal resolvent is bounded on the initialized mean branch.
This avoids inserting a separate bound for diagonal blocks into initialization. -/
noncomputable section
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem Pencil.actual_diagonal_bound_on_mean_branch (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r) (i : Fin (N+1))
    (hsmall : (d+1:ℝ)^2*‖D.M z‖*
      (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+‖L.schurDysonError z X i‖)≤1/2) :
    ‖L.physicalResolvent z X i i‖≤2*‖D.M z‖ ∧
    ‖L.physicalResolvent z X i i-D.M z‖≤
      2*(d+1:ℝ)^2*‖D.M z‖^2*
        (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+‖L.schurDysonError z X i‖) := by
  let u := (d+1:ℝ)^2*‖D.M z‖*
    (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+‖L.schurDysonError z X i‖)
  have hu : 0≤u := by dsimp [u]; positivity
  have hd := L.actual_diagonal_deviation_norm_le hL D z hz X hX i
  have hd' : ‖L.physicalResolvent z X i i-D.M z‖≤u*‖L.physicalResolvent z X i i‖ := by
    convert hd using 1 <;> dsimp [u] <;> ring
  have ht : ‖L.physicalResolvent z X i i‖≤‖D.M z‖+‖L.physicalResolvent z X i i-D.M z‖ := by
    simpa only [add_sub_cancel] using norm_add_le (D.M z) (L.physicalResolvent z X i i-D.M z)
  have hs : u*‖L.physicalResolvent z X i i‖≤(1/2)*‖L.physicalResolvent z X i i‖ :=
    mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hg : ‖L.physicalResolvent z X i i‖≤2*‖D.M z‖ := by linarith
  refine ⟨hg,?_⟩
  exact (hd'.trans (mul_le_mul_of_nonneg_left hg hu)).trans_eq (by dsimp [u]; ring)

/-- Small actual local sources and the fixed stability radius improve every
point of the small mean branch quantitatively. -/
theorem Pencil.actual_mean_branch_source_bound (L : Pencil k d) {p : NCPolynomial k}
    (hL : L.Realizes p) (D : DysonData L) (z : ℂ) (hz : z.im≠0)
    (X : Fin k→Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r)
    (C e : ℝ) (hC : 0≤C) (he : 0≤e)
    (hStable : StableWithBound (L.stability (D.M z) (D.M z)) C)
    (hsource : ∀i,‖L.schurDysonError z X i‖≤e)
    (hdiagSmall : (d+1:ℝ)^2*‖D.M z‖*
      (‖L.varianceCLM‖*‖L.resolventMean z X-D.M z‖+e)≤1/2)
    (hstableSmall : (C*(d+1:ℝ)^2*‖D.M z‖*‖L.varianceCLM‖)*
      ‖L.resolventMean z X-D.M z‖≤1/2) :
    ‖L.resolventMean z X-D.M z‖≤4*C*(d+1:ℝ)^2*‖D.M z‖^2*e := by
  have hg (i) : ‖L.physicalResolvent z X i i‖≤2*‖D.M z‖ :=
    (L.actual_diagonal_bound_on_mean_branch hL D z hz X hX i
      ((mul_le_mul_of_nonneg_left (add_le_add_left (hsource i) _) (by positivity)).trans hdiagSmall)).1
  exact (L.actual_resolventMean_source_bound hL D z hz X hX C e (2*‖D.M z‖)
    hC he (by positivity) hStable hsource hg hstableSmall).trans_eq (by ring)

end PolynomialWigner
