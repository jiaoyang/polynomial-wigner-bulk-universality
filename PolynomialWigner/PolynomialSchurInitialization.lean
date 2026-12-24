import PolynomialWigner.PolynomialBlockTraceConcentration
import PolynomialWigner.SchurCoefficientEvents
import PolynomialWigner.HighImaginaryPath

/-! Initialization for any actual polynomial Schur background. Polynomial
trace concentration and the original Wigner input event identify the branch
uniformly over the entire horizontal line at increasing imaginary height. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1000000

 theorem eventually_resolventMean_highImaginary_of_polynomial_background
    (P : Pencil k d) (D : DysonData P)
    (PD : Matrix (Fin (d+1)) (Fin (d+1)) (NCPolynomial k))
    (T : ∀N : ℕ,∀ω : Ω,P.SchurRepresentation (fun r=>W.X (N+1) r ω))
    (hbackground : ∀N ω,(T N ω).backgroundMean=W.normalizedPolynomialBlockTrace PD (N+1) ω)
    (v : ℝ→ℝ) (hv : ∀R,0≤v R) (hpv : CutoffPolynomialBound v)
    (hV : ∀N ω R,1≤R → (∀r,L2ActionBound (W.X (N+1) r ω) R) →
      L2ActionBound (T N ω).V (v R))
    (hlimit : Tendsto D.M (cocompact ℂ) (𝓝 (polynomialBlockTraceLimit PD)))
    (γ : ℝ) (hγ : 0<γ) {ε s : ℝ} (hε : 0<ε) (hs : 0<s) :
    ∀ᶠN : ℕ in atTop,μ {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-D.M (highImaginaryParameter E γ N)‖}≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s)) := by
  have hε3 : 0<ε/3 := by positivity
  have hs1 : 0<s+1 := by linarith
  obtain ⟨δ,hδ,hvsmall⟩ := hpv.rpow_loss (show 0<γ/4 by positivity)
  have hinput := (tendsto_add_atTop_nat 1).eventually
    (W.eventually_uniform_l2ActionBound_probability δ (s+1) hδ hs1)
  have hback := (tendsto_add_atTop_nat 1).eventually
    (W.eventually_normalizedPolynomialBlockTrace_close PD hε3 hs1)
  have hm := eventually_highImaginary_close_of_tendsto hlimit hγ hε3
  have hpow : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-γ/2)) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (half_pos hγ)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [neg_div] using ht
  filter_upwards [hback,hinput,hm,hpow.eventually (gt_mem_nhds hε3),
    (tendsto_add_atTop_nat 1).eventually hvsmall,eventually_ge_atTop 1]
    with N hbackN hinputN hmN hpowN hvN hN1
  let V := ((N+1:ℕ):ℝ)^(γ/4)
  let R := ((N+1:ℕ):ℝ)^δ
  let η := ((N+1:ℕ):ℝ)^γ
  have hVpos : 0<V := Real.rpow_pos_of_pos (by positivity) _
  have hη : 0<η := Real.rpow_pos_of_pos (by positivity) _
  have hR : 1≤R := Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) hδ.le
  have hevent : {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-D.M (highImaginaryParameter E γ N)‖} ⊆
      {ω|ε/3<‖W.normalizedPolynomialBlockTrace PD (N+1) ω-polynomialBlockTraceLimit PD‖} ∪
      {ω|∃r,¬L2ActionBound (W.X (N+1) r ω) R} := by
    intro ω hω
    obtain ⟨E,hω⟩ := hω
    by_contra hn
    simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_lt,not_exists,not_not] at hn
    have hVT : L2ActionBound (T N ω).V V :=
      (hV N ω R hR hn.2).mono (hv R) ((le_abs_self _).trans hvN)
    have herr := (T N ω).resolventMean_initial_error_bound D (polynomialBlockTraceLimit PD)
      E η V hη hVpos.le hVT
    have hquot : V^2/η=((N+1:ℕ):ℝ)^(-γ/2) := highImaginary_cutoff_quotient γ N
    rw [hquot,hbackground] at herr
    change ‖P.resolventMean (highImaginaryParameter E γ N) (fun r=>W.X (N+1) r ω)-
      D.M (highImaginaryParameter E γ N)‖≤
      ((N+1:ℕ):ℝ)^(-γ/2)+
      ‖W.normalizedPolynomialBlockTrace PD (N+1) ω-polynomialBlockTraceLimit PD‖+
      ‖D.M (highImaginaryParameter E γ N)-polynomialBlockTraceLimit PD‖ at herr
    have hmE := hmN E
    linarith [hn.1]
  have hsum : μ {ω|∃E : ℝ,ε<‖P.resolventMean (highImaginaryParameter E γ N)
      (fun r=>W.X (N+1) r ω)-D.M (highImaginaryParameter E γ N)‖}≤
      ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(s+1)))+
      ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(s+1))) := by
    apply (measure_mono hevent).trans
    exact (measure_union_le _ _).trans (add_le_add hbackN hinputN)
  apply hsum.trans
  rw [←ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)]
  apply ENNReal.ofReal_le_ofReal
  have hnpos : (0:ℝ)<(N+1:ℕ) := by positivity
  have hn2 : (2:ℝ)≤(N+1:ℕ) := by exact_mod_cast (show 2≤N+1 by omega)
  calc
    _=2*(((N+1:ℕ):ℝ)^(-(s+1))) := by ring
    _≤((N+1:ℕ):ℝ)*(((N+1:ℕ):ℝ)^(-(s+1))) :=
      mul_le_mul_of_nonneg_right hn2 (Real.rpow_nonneg hnpos.le _)
    _=((N+1:ℕ):ℝ)^(-s) := by
      rw [show -(s+1)=-s-1 by ring,Real.rpow_sub hnpos,Real.rpow_one]
      field_simp

end WignerInput
end PolynomialWigner
