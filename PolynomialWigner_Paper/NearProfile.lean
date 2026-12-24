import PolynomialWigner_Paper.WindowEnergy

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {ξ M : ℝ}

theorem starPos (hn : 0 < N) : 0 < etaStar N := Real.rpow_pos_of_pos (by positivity) _
theorem refPos (hn : 0 < N) : 0 < refHeight N := Real.rpow_pos_of_pos (by positivity) _
theorem tenthPos (hn : 0 < N) : 0 < tenth N := Real.rpow_pos_of_pos (by positivity) _

theorem refRatio (hn : 0 < N) : refHeight N = etaStar N * tenth N := by
  unfold refHeight etaStar tenth
  rw [← Real.rpow_add (by positivity : 0 < (N:ℝ))]
  norm_num

theorem refSquare (hn : 0 < N) :
    (N:ℝ)*etaStar N = ((N:ℝ)*refHeight N*tenth N)^2 := by
  have hN : 0 < (N:ℝ) := by positivity
  have he (u : ℝ) : (N:ℝ)*(N:ℝ)^u = (N:ℝ)^((1:ℝ)+u) := by
    rw [Real.rpow_add hN,Real.rpow_one]
  unfold refHeight etaStar tenth
  rw [he,he,← Real.rpow_add hN,← Real.rpow_mul_natCast hN.le]
  norm_num

theorem floorRef (hn : 0 < N) (hx : ξ < 1/10) : floorHeight N ξ ≤ refHeight N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

theorem refClose : ∀ᶠ N in atTop, refHeight N ≤ etaStar N/2 := by
  have hh : ∀ᶠ N in atTop, tenth N ≤ 1/2 := by
    simpa only [floorHeight,show (9:ℝ)/10-1 = -1/10 by norm_num,tenth] using
      floorSmall (by norm_num : (9:ℝ)/10 < 1) (by norm_num : (0:ℝ)<1/2)
  filter_upwards [hh,eventually_gt_atTop 0] with N h hn
  rw [refRatio hn]
  exact (mul_le_mul_of_nonneg_left h (starPos hn).le).trans_eq (by ring)

theorem refNear (E : ℝ) (hn : 0 < N) :
    ‖refPoint E N-(E:ℂ)‖ = refHeight N ∧ |(refPoint E N).im| = refHeight N := by
  simp [refPoint,upper,norm_mul,abs_of_pos (refPos hn)]

theorem diagAtMicro (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (hn : 0 < N) (hm : 0 < M) (a : Near E M ξ N (spectralParameter N E b.sigma w)) :
    (∑ i, ‖((x i:ℂ)-spectralParameter N E b.sigma w)⁻¹‖ * devSize x E b V i) ≤
      (Real.sqrt (M*b.sigma)*N*Real.sqrt ‖scalar x E b w‖)*Real.sqrt (win x E b V) := by
  have hs := sigmaPos b
  apply diagPair _ _ _ _ _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (norm_nonneg _)]
  simpa only [norm_inv,inv_pow,one_div] using microWardBound x E b w hn a

theorem diagAtRef (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (hn : 0 < N) (hc : 0 < C) (cnt : Counts x E (etaStar N) C) :
    (∑ i, ‖((x i:ℂ)-refPoint E N)⁻¹‖ * devSize x E b V i) ≤
      (Real.sqrt C*N*tenth N)*Real.sqrt (win x E b V) := by
  let u := fun i => if |x i-E| ≤ etaStar N then (1:ℝ)/refHeight N else 0
  have ht := refPos hn
  have he := (refNear E hn).2
  have hz : (refPoint E N).im ≠ 0 := abs_pos.mp (he.symm ▸ ht)
  have hu : (∑ i, u i ^ 2) ≤ (Real.sqrt C*N*tenth N)^2 := by
    have ha : (∑ i, u i ^2) =
        radiusCount (fun i => |x i-E|) (etaStar N)*(1/refHeight N)^2 := by
      unfold radiusCount
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold u
      split <;> simp
    rw [ha]
    apply (mul_le_mul_of_nonneg_right (cnt _ le_rfl) (sq_nonneg _)).trans_eq
    rw [mul_assoc C,refSquare hn,mul_pow (Real.sqrt C * N),mul_pow (Real.sqrt C),
      Real.sq_sqrt hc.le]
    field_simp
    ring
  have := tenthPos hn
  apply le_trans _ (diagPair x E b V u (by positivity) hu)
  apply Finset.sum_le_sum
  intro i _
  unfold devSize u
  split
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_inv,← one_div,← he]
    exact (denominator _ hz).2
  · simp

#print axioms diagAtRef
end PolynomialWigner.Paper45
