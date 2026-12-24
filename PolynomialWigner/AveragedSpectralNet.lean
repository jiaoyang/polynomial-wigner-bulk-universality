import PolynomialWigner.SpectralGridUpperCover
import PolynomialWigner.ConditionRRectangle
import PolynomialWigner.EntrywiseDysonBranch

/-! A deterministic continuum transfer for averaged resolvents. Uniform
entrywise boundedness supplies the polynomial spectral Lipschitz constant. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ}

 theorem Pencil.resolventMean_spectral_norm_sub_le (P : Pencil k d)
    {p : NCPolynomial k} (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0) (B : ℝ) (hB : 0 ≤ B)
    (hGz : ∀i j,‖P.physicalResolvent z X i j‖ ≤ B)
    (hGw : ∀i j,‖P.physicalResolvent w X i j‖ ≤ B) :
    ‖P.resolventMean z X-P.resolventMean w X‖ ≤ ((N+1:ℕ):ℝ)*B^2*‖z-w‖ := by
  have he : P.resolventMean z X-P.resolventMean w X=
      blockVectorMean (fun i=>P.physicalResolvent z X i i-P.physicalResolvent w X i i) :=
    (blockVectorMean_sub _ _).symm
  rw [he]
  apply (norm_blockVectorMean_le _).trans
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (P.physicalResolvent_spectral_norm_sub_le hP X hX z w hz hw B B hB hB hGz hGw i i).trans_eq
  ring

 theorem Pencil.mean_error_spectral_step (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (D : DysonData P) (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (hX : ∀r,(X r).conjTranspose=X r) (z w : ℂ) (hz : z.im≠0) (hw : w.im≠0)
    (B L : ℝ) (hB : 0 ≤ B)
    (hGz : ∀i j,‖P.physicalResolvent z X i j‖ ≤ B)
    (hGw : ∀i j,‖P.physicalResolvent w X i j‖ ≤ B)
    (hM : ‖D.M z-D.M w‖ ≤ L*‖z-w‖) :
    ‖P.resolventMean z X-D.M z‖ ≤ ‖P.resolventMean w X-D.M w‖+
      (((N+1:ℕ):ℝ)*B^2+L)*‖z-w‖ := by
  have hd := P.resolventMean_spectral_norm_sub_le hP X hX z w hz hw B hB hGz hGw
  have he : P.resolventMean z X-D.M z=(P.resolventMean z X-P.resolventMean w X)+
      (P.resolventMean w X-D.M w)-(D.M z-D.M w) := by abel
  rw [he]
  apply ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  nlinarith

 theorem Pencil.averaged_error_of_rectangle_grid (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (X : Fin k → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (t B A : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (mesh : ℕ) (hmesh : 0 < mesh)
    (hG : ∀z∈spectralRectangle (E-R.width) (E+R.width) t 1,∀i j,
      ‖P.physicalResolvent z X i j‖ ≤ B)
    (hgrid : ∀j : Fin (mesh+1)×Fin (mesh+1),
      let w:=spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j
      ‖P.resolventMean w X-D.M w‖ ≤ A/(((N+1:ℕ):ℝ)*w.im)) :
    ∀z∈spectralRectangle (E-R.width) (E+R.width) t 1,
      ‖P.resolventMean z X-D.M z‖ ≤ A/(((N+1:ℕ):ℝ)*z.im)+
        (((N+1:ℕ):ℝ)*B^2+R.lipschitz)*((2*R.width+1)/(mesh:ℝ)) := by
  intro z hz
  obtain ⟨j,habove,hclose⟩ := spectralGridPoint_cover_above hmesh hmesh hz
  let w := spectralGridPoint (E-R.width) (E+R.width) t 1 mesh mesh j
  have hw := spectralGridPoint_mem (show E-R.width ≤ E+R.width by linarith [R.width_pos]) ht1 hmesh hmesh j
  have hzpos := ht.trans_le hz.2.1
  have hwpos := ht.trans_le hw.2.1
  have hstep := P.mean_error_spectral_step hP D X hX z w hzpos.ne' hwpos.ne' B R.lipschitz hB
    (hG z hz) (hG w hw) (R.lip t 1 ht z hz w hw)
  have hscale : A/(((N+1:ℕ):ℝ)*w.im) ≤ A/(((N+1:ℕ):ℝ)*z.im) :=
    div_le_div_of_nonneg_left hA (by positivity) (mul_le_mul_of_nonneg_left habove (by positivity))
  have hclose' : ‖z-w‖ ≤ (2*R.width+1)/(mesh:ℝ) := by
    apply hclose.trans
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  apply hstep.trans
  exact add_le_add ((hgrid j).trans hscale) (mul_le_mul_of_nonneg_left hclose' (by
    have hh := R.lipschitz_pos.le
    positivity))

end PolynomialWigner
