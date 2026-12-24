import PolynomialWigner.GaussianLoopIdentity

/-! Uniform moments from the exact finite Gaussian loop identity, without an ordinary local law. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
set_option maxHeartbeats 1000000

theorem uniform_resolvent_moments_of_gaussian_loop {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (β : Beta)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (center : ℝ)
    (hx : ∀ N i, Measurable (fun ω => x N ω i))
    (h : GaussianFiniteLoopIdentity μ β x center) (K : Set ℂ)
    (hK : IsCompact K) (hKoff : ∀ w ∈ K, w.im ≠ 0) (q : ℕ) :
    ∃ C : ℝ, ∀ N, ∀ w ∈ K,
      (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ q ∂μ) ≤ C := by
  let K' : Set ℂ := K ∪ star '' K
  have hK' : IsCompact K' := hK.union (hK.image continuous_star)
  have hK'off : ∀ w ∈ K', w.im ≠ 0 := by
    intro w hw
    rcases hw with hw | ⟨v, hv, rfl⟩
    · exact hKoff w hw
    · simpa using hKoff v hv
  have hstar : ∀ w ∈ K', star w ∈ K' := by
    intro w hw
    rcases hw with hw | ⟨v, hv, rfl⟩
    · exact Or.inr ⟨w, hw, rfl⟩
    · exact Or.inl (by simpa using hv)
  obtain ⟨δ, hδ, hδK⟩ := hK'.exists_forall_le'
    Complex.continuous_im.abs.continuousOn
    (fun w hw => abs_pos.mpr (hK'off w hw))
  have haux (w : ℂ) (hw : w ∈ K') :
      ∀ a, momentAux q w a ∈ K' := by
    intro a
    rcases momentAux_eq_or q w a with ha | ha
    · rw [ha]; exact hw
    · rw [ha]; exact hstar w hw
  obtain ⟨R,hR⟩ := hK'.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K')
  have hsmall : ∀ᶠ N in atTop, ∀ w ∈ K',
      ‖∫ ω, gaussianLoopIntegrand β (x N ω) center w (momentAux q w) ∂μ‖ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with N hN w hw
    rw [h N (by omega) _ w (hK'off w hw) (momentAux q w)
      (fun a => hK'off _ (haux w hw a))]
    norm_num
  let D : ℝ := 1 / δ + 1 + 2 * (q + (q + 2) : ℕ) / δ ^ 2 + max R 0
  have hD : 0 < D := by dsimp [D]; positivity
  let B : ℝ := 2 + 2 * D * (1 + (2 * D) ^ (2 * q + 3))
  have hcoeff (w : ℂ) (hw : w ∈ K') (hwi : 0 < w.im) :
      1 / w.im + 1 + 2 * (q + (q + 2) : ℕ) / w.im ^ 2 + ‖w‖ ≤ D := by
    have hl : δ ≤ w.im := by simpa [abs_of_pos hwi] using hδK w hw
    have h1 := one_div_le_one_div_of_le hδ hl
    have h2 := div_le_div_of_nonneg_left
      (show (0 : ℝ) ≤ 2 * (q + (q + 2) : ℕ) by positivity)
      (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hl 2)
    exact add_le_add (add_le_add (add_le_add_right h1 1) h2)
      ((hR w hw).trans (le_max_left R 0))
  have hlargeUpper : ∀ᶠ N in atTop, ∀ w ∈ K', 0 < w.im →
      (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ) ≤ B := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with N hN hNpos w hw hwi
    have hm (j : ℕ) := integrable_microscopicResolvent_norm_pow
      (μ := μ) (hx N) center (hK'off w hw) j
    have hloop := integrable_gaussianLoopIntegrand (μ := μ) (hx N) β center (hK'off w hw)
      (momentAux q w) (fun a => hK'off _ (haux w hw a))
    have hrem (ω : Ω) :
        ‖gaussianLoopIntegrand β (x N ω) center w (momentAux q w) -
          ((‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) : ℝ) : ℂ)‖ ≤
          D * (1 + ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 3)) :=
      (norm_gaussianLoop_remainder_upper (by omega : 0<N) β (x N ω) center q hwi).trans
        (mul_le_mul_of_nonneg_right (hcoeff w hw hwi) (by positivity))
    have habs := integral_moment_bound_of_loop μ
      (fun ω => ‖microscopicResolvent (x N ω) center w‖)
      (fun ω => gaussianLoopIntegrand β (x N ω) center w (momentAux q w))
      (fun _ => norm_nonneg _) (2 * q + 3) hD (hm _) (hm _) hloop (hN w hw) hrem
    simpa [B] using habs
  have hlarge : ∀ᶠ N in atTop, ∀ w ∈ K',
      (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ) ≤ B := by
    filter_upwards [hlargeUpper] with N hN w hw
    by_cases hwi : 0 < w.im
    · exact hN w hw hwi
    · have hneg : w.im < 0 := lt_of_le_of_ne (le_of_not_gt hwi) (hK'off w hw)
      have hpos : 0 < (star w).im := by simpa using neg_pos.mpr hneg
      simpa only [microscopicResolvent_reflection, norm_star] using
        hN (star w) (hstar w hw) hpos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hlarge
  let B₀ : ℝ := ((N₀ : ℝ) / δ + |center|) ^ (2 * q + 4)
  have hall (N : ℕ) (w : ℂ) (hw : w ∈ K') :
      (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ) ≤ max B B₀ := by
    by_cases hN : N₀ ≤ N
    · exact (hN₀ N hN w hw).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right B B₀)
      have hb (ω : Ω) :
          ‖microscopicResolvent (x N ω) center w‖ ≤ (N₀ : ℝ) / δ + |center| := by
        have hNN : (N : ℝ) ≤ N₀ := by exact_mod_cast (le_of_lt (lt_of_not_ge hN))
        exact (norm_microscopicResolvent_le (x N ω) center (hK'off w hw)).trans
          (add_le_add_right
            ((div_le_div_of_nonneg_left (Nat.cast_nonneg N) hδ (hδK w hw)).trans
              (div_le_div_of_nonneg_right hNN hδ.le)) _)
      calc
        (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ) ≤
            ∫ _ω : Ω, B₀ ∂μ :=
          integral_mono (integrable_microscopicResolvent_norm_pow (hx N) center (hK'off w hw) _)
            (integrable_const _) (fun ω => pow_le_pow_left₀ (norm_nonneg _) (hb ω) _)
        _ = B₀ := by simp
  refine ⟨1 + max B B₀, fun N w hw => ?_⟩
  have hw' : w ∈ K' := Or.inl hw
  calc
    (∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ q ∂μ) ≤
        ∫ ω, 1 + ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ :=
      integral_mono (integrable_microscopicResolvent_norm_pow (hx N) center (hKoff w hw) _)
        ((integrable_const 1).add
          (integrable_microscopicResolvent_norm_pow (hx N) center (hKoff w hw) _))
        (fun _ => pow_le_one_add_pow_of_le (norm_nonneg _) (by omega))
    _ = 1 + ∫ ω, ‖microscopicResolvent (x N ω) center w‖ ^ (2 * q + 4) ∂μ := by
      rw [integral_add (integrable_const 1)
        (integrable_microscopicResolvent_norm_pow (hx N) center (hKoff w hw) _)]
      simp
    _ ≤ 1 + max B B₀ := add_le_add_left (hall N w hw') _

end PolynomialWigner
