import PolynomialWigner.MinimalBackgroundTraceConcentration
import PolynomialWigner.MinimalGlobalOverlapBudget
import PolynomialWigner.HighImaginaryPath

/-! The actual averaged generalized resolvent starts on the physical branch
at polynomially increasing imaginary height, from original Wigner assumptions. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem eventually_minimalResolventMean_highImaginary_uniform
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (γ : ℝ) (hγ : 0<γ) {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
    ∀ᶠ N : ℕ in atTop,μ {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-S.M (highImaginaryParameter E γ N)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-D)) := by
  intro P S
  have hε3 : 0<ε/3 := by positivity
  have hD1 : 0<D+1 := by linarith
  have hsize : StochasticallyDominated μ
      (fun N ω=>minimalSchurLiftSize p b₀ hb hr B (fun r=>W.X N r ω)) (fun _=>1) := by
    exact W.minimalSchurLift_stochasticallyDominated p b₀ hb hr B
  have hv := (tendsto_add_atTop_nat 1).eventually (hsize.2 (γ/4) (D+1) (by positivity) hD1)
  have hm := eventually_highImaginary_close_of_tendsto S.tendsto_M hγ hε3
  have hpow : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-γ/2)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (half_pos hγ)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [neg_div] using ht
  filter_upwards [W.eventually_minimalBackgroundMean_close p hp b₀ hN hb hr ho hs B hε3 hD1,
    hv,hm,hpow.eventually (gt_mem_nhds hε3),eventually_ge_atTop 1] with N hback hvN hmN hpowN hN1
  let v := ((N+1:ℕ):ℝ)^(γ/4)
  let η := ((N+1:ℕ):ℝ)^γ
  have hvpos : 0<v := Real.rpow_pos_of_pos (by positivity) _
  have hη : 0<η := Real.rpow_pos_of_pos (by positivity) _
  have hevent : {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-S.M (highImaginaryParameter E γ N)‖} ⊆
      {ω|ε/3<‖W.minimalBackgroundMean p b₀ hb hr B N ω-S.limit‖} ∪
      {ω|v < |minimalSchurLiftSize p b₀ hb hr B (fun r=>W.X (N+1) r ω)|} := by
    intro ω hω
    obtain ⟨E,hω⟩ := hω
    by_contra hn
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_lt] at hn
    have hvbound : minimalSchurLiftSize p b₀ hb hr B (fun r=>W.X (N+1) r ω)≤v :=
      (le_abs_self _).trans hn.2
    let T := polynomialMinimalPencilSchurRepresentation p hp b₀ hN hb hr ho hs B
      (fun r=>W.X (N+1) r ω) (fun r=>W.hermitian (N+1) r ω)
    have hV : L2ActionBound T.V v :=
      (minimalSchurLiftSize_action p b₀ hb hr B (fun r=>W.X (N+1) r ω)).mono
        (minimalSchurLiftSize_nonneg p b₀ hb hr B (fun r=>W.X (N+1) r ω)) hvbound
    have herr := T.resolventMean_initial_error_bound S.dysonData S.limit E η v hη hvpos.le hV
    have hquot : v^2/η=((N+1:ℕ):ℝ)^(-γ/2) := highImaginary_cutoff_quotient γ N
    rw [hquot] at herr
    change ‖P.resolventMean (highImaginaryParameter E γ N) (fun r=>W.X (N+1) r ω)-
      S.M (highImaginaryParameter E γ N)‖≤
      ((N+1:ℕ):ℝ)^(-γ/2)+‖W.minimalBackgroundMean p b₀ hb hr B N ω-S.limit‖+
      ‖S.M (highImaginaryParameter E γ N)-S.limit‖ at herr
    change ε<‖P.resolventMean (highImaginaryParameter E γ N) (fun r=>W.X (N+1) r ω)-
      S.M (highImaginaryParameter E γ N)‖ at hω
    have hmE := hmN E
    linarith [hn.1]
  have hsum : μ {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-S.M (highImaginaryParameter E γ N)‖}≤
      ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(D+1)))+
      ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(D+1))) := by
    apply (measure_mono hevent).trans
    apply (measure_union_le _ _).trans
    apply add_le_add hback
    simpa only [mul_one] using hvN
  apply hsum.trans
  rw [←ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)]
  apply ENNReal.ofReal_le_ofReal
  have hnpos : (0:ℝ)<(N+1:ℕ) := by positivity
  have hn2 : (2:ℝ)≤(N+1:ℕ) := by exact_mod_cast (show 2≤N+1 by omega)
  calc
    _=2*(((N+1:ℕ):ℝ)^(-(D+1))) := by ring
    _≤((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)^(-(D+1))) :=
      mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg hnpos.le _)
    _=((N+1:ℕ):ℝ)^(-D) := by
      rw [show -(D+1)=-D-1 by ring,Real.rpow_sub hnpos,Real.rpow_one]
      field_simp

/-- The fixed-energy specialization of the single uniform initialization event. -/
theorem eventually_minimalResolventMean_highImaginary_close
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p)
    (b₀ : PolynomialMinimalState p) (hN : ∀r,polynomialMinimalTuple p r b₀=0)
    (hb : polynomialReciprocalOutput p b₀=1)
    (hr : DescriptorReachable (polynomialReciprocalTuple p) b₀)
    (ho : Observable (polynomialReciprocalTuple p) (polynomialReciprocalOutput p))
    (hs : ∀w,polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w b₀)=
      star (polynomialReciprocalOutput p (wordProduct (polynomialReciprocalTuple p) w.reverse b₀)))
    (B : Basis κ ℂ (LinearMap.ker (polynomialReciprocalOutput p)))
    (E γ : ℝ) (hγ : 0<γ) {ε D : ℝ} (hε : 0<ε) (hD : 0<D) :
    let P := polynomialMinimalPencil p hp b₀ hb hr hs B
    let S := minimalFockSchurRealization p hp b₀ hN hb hr ho hs B
    ∀ᶠ N : ℕ in atTop,μ {ω|ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-S.M (highImaginaryParameter E γ N)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-D)) := by
  intro P S
  filter_upwards [W.eventually_minimalResolventMean_highImaginary_uniform
    p hp b₀ hN hb hr ho hs B γ hγ hε hD] with N hN
  apply (measure_mono ?_).trans hN
  intro ω hω
  exact ⟨E,hω⟩

end WignerInput
end PolynomialWigner
