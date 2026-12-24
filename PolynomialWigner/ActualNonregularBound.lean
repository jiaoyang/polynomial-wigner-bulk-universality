import PolynomialWigner.NonregularResolventCoordinate
import PolynomialWigner.RegularBoundaryTraceBounds

/-! Lemma 3.6 for the actual pencil on an averaged one-resolvent event.
All distinguished-coordinate estimates are derived from that event and the
regular physical Dyson branch, uniformly before the matrix size is chosen. -/
noncomputable section
open scoped Topology
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

def signedSpectralPoint (E η : ℝ) (s : Bool) : ℂ :=
  if s then (E:ℂ)+(η:ℂ)*Complex.I else (E:ℂ)-(η:ℂ)*Complex.I

theorem norm_signedSpectralPoint_sub (E η : ℝ) (hη : 0 ≤ η) (s : Bool) :
    ‖signedSpectralPoint E η s-(E:ℂ)‖ = η := by
  cases s <;> simp [signedSpectralPoint, sub_sub_cancel_left, norm_mul, abs_of_nonneg hη]

theorem abs_im_signedSpectralPoint (E η : ℝ) (hη : 0 ≤ η) (s : Bool) :
    |(signedSpectralPoint E η s).im| = η := by
  cases s <;> simp [signedSpectralPoint, abs_of_nonneg hη]

theorem Pencil.distinguished_twoResolvent_swap {k d N : ℕ} (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (B : InternalMatrix d)
    (zs zt : ℂ) (hs : IsUnit (P.evaluate zs X)) (ht : IsUnit (P.evaluate zt X)) :
    Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent zs zt X B)) =
    Matrix.trace (distinguished d*physicalBlockMean a (P.physicalTwoResolvent zt zs X B)) := by
  by_cases hz : zs=zt
  · rw [hz]
  rw [P.distinguished_spectral_difference X a B zs zt hs ht hz,
    P.distinguished_spectral_difference X a B zt zs ht hs (Ne.symm hz)]
  rw [← neg_sub zs zt, ← neg_sub
    (Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zs X)))
    (Matrix.trace (B*physicalBlockMean a (P.physicalResolvent zt X))), neg_div_neg_eq]

theorem norm_sub_center_le_half_circle {E η : ℝ} {z w : ℂ}
    (hz : ‖z-(E:ℂ)‖ = η) (hw : w ∈ Metric.closedBall z (η/2)) :
    ‖w-(E:ℂ)‖ ≤ 3*η/2 := by
  have hw' : ‖w-z‖ ≤ η/2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hh := norm_add_le (w-z) (z-(E:ℂ))
  rw [sub_add_sub_cancel, hz] at hh
  linarith

/-- Uniform actual distinguished output bound for all four sign pairs.
The sole random-event hypothesis is the averaged one-resolvent estimate in
the small spectral neighborhood used by the proof. -/
theorem actual_nonregular_coordinate_bound {k d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (D : DysonData P)
    (E : ℝ) (b : BoundaryData d) (hR : RegularAt D E b) (hHol : UpperHolomorphic D)
    (B : InternalMatrix d) (hB : Matrix.trace (b.P*B) = 0) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∀ X : Fin k → Matrix (Fin N) (Fin N) ℂ, (∀ j, (X j).conjTranspose = X j) →
      ∀ η Δ : ℝ, 0 < η → η < η₀ → 0 ≤ Δ →
      (∀ w : ℂ, ‖w-(E:ℂ)‖ < 2*η → η/2 ≤ |w.im| →
        ‖Matrix.trace (B*(physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent w X)-D.M w))‖ ≤
          Δ/((N:ℝ)*|w.im|)) →
      ∀ s t : Bool,
        ‖Matrix.trace (distinguished d*physicalBlockMean (N:ℂ)⁻¹
          (P.physicalTwoResolvent (signedSpectralPoint E η s) (signedSpectralPoint E η t) X B))‖ ≤
            C+4*Δ/((N:ℝ)*η^2) := by
  obtain ⟨r,C,hr,hC,hbounds⟩ := regular_boundary_trace_bounds D E b hR hHol B
  refine ⟨r/4,C,by positivity,hC,fun N hN X hX η Δ hη hηr hΔ herr => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hnear (s : Bool) : ‖signedSpectralPoint E η s-(E:ℂ)‖ < r := by
    rw [norm_signedSpectralPoint_sub E η hη.le]
    linarith
  have hu (s : Bool) : IsUnit (P.evaluate (signedSpectralPoint E η s) X) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    apply (hP N X _ hX ?_).1
    have hh := abs_im_signedSpectralPoint E η hη.le s
    intro hz
    rw [hz, abs_zero] at hh
    linarith
  let g : ℂ → ℂ := fun w => Matrix.trace (B*D.M w)
  have hsame (s : Bool) :
      ‖Matrix.trace (distinguished d*physicalBlockMean (N:ℂ)⁻¹
        (P.physicalTwoResolvent (signedSpectralPoint E η s) (signedSpectralPoint E η s) X B))‖ ≤
          C+4*Δ/((N:ℝ)*η^2) := by
    let z := signedSpectralPoint E η s
    have hz : |z.im|=η := abs_im_signedSpectralPoint E η hη.le s
    have hzg : ‖z-(E:ℂ)‖=η := norm_signedSpectralPoint_sub E η hη.le s
    have hgpoint (w : ℂ) (hw : w ∈ Metric.closedBall z (η/2)) : AnalyticAt ℂ g w := by
      have hwE := norm_sub_center_le_half_circle hzg hw
      have hwE' : ‖w-(E:ℂ)‖ < r := by linarith
      have hwi := im_ne_zero_on_closedBall (show η/2 < |z.im| by rw [hz]; linarith) hw
      rcases lt_or_gt_of_ne hwi with hm | hp
      · exact ((hbounds w hwE').2 hm).1
      · exact ((hbounds w hwE').1 hp).1
    have hg : DiffContOnCl ℂ g (Metric.ball z (η/2)) := by
      apply DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z (η/2)) _ (Set.Subset.refl _)
      exact fun w hw => (hgpoint w hw).differentiableAt.differentiableWithinAt
    have hD : ‖deriv g z‖ ≤ C := by
      have hcenter := hbounds z (hnear s)
      cases s with
      | false => exact (hcenter.2 (by simpa [z,signedSpectralPoint] using neg_neg_of_pos hη)).2.2
      | true => exact (hcenter.1 (by simpa [z,signedSpectralPoint] using hη)).2.2
    apply P.distinguished_sameSign_localLaw_scale p hP hN X hX (N:ℂ)⁻¹ B z hη hΔ hz g hg hD
    intro w hw
    have hwE := norm_sub_center_le_half_circle hzg (Metric.sphere_subset_closedBall hw)
    have he := herr w (by linarith) (half_height_circle_lower_im hz hw)
    simpa only [g, mul_sub, Matrix.trace_sub] using he
  have hcross :
      ‖Matrix.trace (distinguished d*physicalBlockMean (N:ℂ)⁻¹
        (P.physicalTwoResolvent (signedSpectralPoint E η true) (signedSpectralPoint E η false) X B))‖ ≤
          C+4*Δ/((N:ℝ)*η^2) := by
    have hEs (s : Bool) :
        ‖Matrix.trace (B*(physicalBlockMean (N:ℂ)⁻¹ (P.physicalResolvent (signedSpectralPoint E η s) X)-
          D.M (signedSpectralPoint E η s)))‖ ≤ Δ/((N:ℝ)*η) := by
      have he := herr (signedSpectralPoint E η s)
        (by rw [norm_signedSpectralPoint_sub E η hη.le]; linarith)
        (by rw [abs_im_signedSpectralPoint E η hη.le]; linarith)
      simpa only [abs_im_signedSpectralPoint E η hη.le] using he
    have hbp := ((hbounds _ (hnear true)).1 (by simpa [signedSpectralPoint] using hη)).2.1
    have hbm := ((hbounds _ (hnear false)).2
      (by simpa [signedSpectralPoint] using neg_neg_of_pos hη)).2.1
    rw [norm_signedSpectralPoint_sub E η hη.le] at hbp hbm
    have hb := P.distinguished_oppositeSign_bound X (N:ℂ)⁻¹ B b hB _ _ (hu true) (hu false) hη
      (by simpa [signedSpectralPoint] using vertical_spectral_gap E η hη.le)
      (D.M (signedSpectralPoint E η true)) (D.M (signedSpectralPoint E η false))
      (hEs true) (hEs false) (by simpa only [mul_sub, Matrix.trace_sub] using hbp)
      (by simpa only [mul_sub, Matrix.trace_sub] using hbm)
    have heq : (Δ/((N:ℝ)*η))/η = Δ/((N:ℝ)*η^2) := by rw [div_div, mul_assoc, ← pow_two]
    rw [heq] at hb
    have hnon : 0 ≤ Δ/((N:ℝ)*η^2) := by positivity
    have hfour : 4*Δ/((N:ℝ)*η^2) = 4*(Δ/((N:ℝ)*η^2)) := by ring
    rw [hfour]
    linarith
  intro s t
  cases s <;> cases t
  · exact hsame false
  · rw [P.distinguished_twoResolvent_swap X (N:ℂ)⁻¹ B _ _ (hu false) (hu true)]
    exact hcross
  · exact hcross
  · exact hsame true

end PolynomialWigner
