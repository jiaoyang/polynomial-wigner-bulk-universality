import PolynomialWigner.WignerTraceMoments

/-! Original Wigner matrices have Euclidean operator size N^o(1), with
arbitrarily small polynomial tail probabilities. Fixed-order moments do not
assert a fixed deterministic operator-norm cutoff with overwhelming probability. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

theorem integral_trace_even_pow_re_le (m N : ℕ) (hN : 0<N) (r : Fin k) :
    (∫ω, (Matrix.trace ((W.X N r ω)^(2*m))).re ∂μ)≤W.traceMomentConstant m*N := by
  rw [show (∫ω, (Matrix.trace ((W.X N r ω)^(2*m))).re ∂μ)=
      (∫ω, Matrix.trace ((W.X N r ω)^(2*m)) ∂μ).re from integral_re (W.trace_pow_integrable N (2*m) r)]
  exact (Complex.re_le_norm _).trans (W.norm_integral_trace_even_pow_le m N hN r)

/-- Quantitative operator-action tail bound for any positive moment order. -/
theorem measure_not_l2ActionBound_le (m N : ℕ) (hm : 0<m) (hN : 0<N)
    (r : Fin k) {R : ℝ} (hR : 0<R) :
    μ {ω | ¬L2ActionBound (W.X N r ω) R}≤
      ENNReal.ofReal (W.traceMomentConstant m*N/R^(2*m)) := by
  let T (ω : Ω) : ℝ := (Matrix.trace ((W.X N r ω)^(2*m))).re
  have hT (ω : Ω) : 0≤T ω := hermitian_trace_even_pow_nonneg _ (W.hermitian N r ω) m
  have hi : Integrable T μ := (W.trace_pow_integrable N (2*m) r).re
  have hs : {ω | ¬L2ActionBound (W.X N r ω) R}⊆{ω | R^(2*m) < |T ω|} := by
    intro ω hω
    change R^(2*m) < |T ω|
    rw [abs_of_nonneg (hT ω)]
    by_contra hn
    exact hω (l2ActionBound_of_trace_even_pow_le _ (W.hermitian N r ω) hm hR.le (not_lt.mp hn))
  have hmark := measure_abs_gt_le_moment (μ:=μ) T 1 (pow_pos hR (2*m))
    (by simpa only [pow_one,abs_of_nonneg (hT _)] using hi)
  simp only [pow_one,abs_of_nonneg (hT _)] at hmark hs
  exact (measure_mono hs).trans (hmark.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (W.integral_trace_even_pow_re_le m N hN r) (pow_nonneg hR.le _))))

/-- The Euclidean operator action is stochastically dominated by one, uniformly
in the finitely many Wigner inputs. No stronger fixed-constant cutoff is used. -/
theorem eventually_l2ActionBound_probability (ε D : ℝ) (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N in atTop, ∀r : Fin k,
      μ {ω | ¬L2ActionBound (W.X N r ω) ((N:ℝ)^ε)}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((D+2)/ε)
  have hmpos : 0<m := by
    have hp : 0<(D+2)/ε := div_pos (by linarith) hε
    have : (0:ℝ)<m := hp.trans hm
    exact_mod_cast this
  have hpower : D+2≤ε*(2*m:ℕ) := by
    have hh := (div_lt_iff₀ hε).mp hm
    have hm0 : (0:ℝ)≤m := Nat.cast_nonneg _
    push_cast
    nlinarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (W.traceMomentConstant m)
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with N hN r
  have hN1 : 1≤N := (le_max_right n₀ 1).trans hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN1
  have hnpos : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hc : W.traceMomentConstant m≤N := hn₀.trans (by exact_mod_cast (le_max_left n₀ 1).trans hN)
  calc
    _≤ENNReal.ofReal (W.traceMomentConstant m*N/((N:ℝ)^ε)^(2*m)) :=
      W.measure_not_l2ActionBound_le m N hmpos (by omega) r (Real.rpow_pos_of_pos hnpos ε)
    _≤ENNReal.ofReal ((N:ℝ)^2/((N:ℝ)^ε)^(2*m)) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hc hnpos.le
    _=ENNReal.ofReal ((N:ℝ)^(2-ε*(2*m:ℕ))) := by
      rw [Real.rpow_sub hnpos,Real.rpow_two,Real.rpow_mul_natCast hnpos.le]
    _≤ENNReal.ofReal ((N:ℝ)^(-D)) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))

/-- One overwhelming event controls all members of the fixed Wigner family. -/
theorem eventually_uniform_l2ActionBound_probability (ε D : ℝ) (hε : 0<ε) (hD : 0<D) :
    ∀ᶠ N in atTop,
      μ {ω | ∃r : Fin k, ¬L2ActionBound (W.X N r ω) ((N:ℝ)^ε)}≤
        ENNReal.ofReal ((N:ℝ)^(-D)) := by
  filter_upwards [W.eventually_l2ActionBound_probability ε (D+1) hε (by linarith),
    eventually_ge_atTop (max k 1)] with N hN hn
  have hnpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hk : (k:ℝ)≤N := by exact_mod_cast (le_max_left k 1).trans hn
  have hpow : 0≤(N:ℝ)^(-(D+1)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc
    _=μ (⋃r : Fin k, {ω | ¬L2ActionBound (W.X N r ω) ((N:ℝ)^ε)}) := by congr 1; ext ω; simp
    _≤∑'r : Fin k,μ {ω | ¬L2ActionBound (W.X N r ω) ((N:ℝ)^ε)} := measure_iUnion_le _
    _≤∑'r : Fin k,ENNReal.ofReal ((N:ℝ)^(-(D+1))) := ENNReal.tsum_le_tsum hN
    _=ENNReal.ofReal ((k:ℝ)*(N:ℝ)^(-(D+1))) := by
      rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hpow)]
      simp
    _≤ENNReal.ofReal ((N:ℝ)*(N:ℝ)^(-(D+1))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk hpow)
    _=ENNReal.ofReal ((N:ℝ)^(-D)) := by
      congr 1
      rw [show -(D+1)=-D-1 by ring,Real.rpow_sub hnpos,Real.rpow_one]
      field_simp

section OperatorNorm
open scoped Matrix.L2OpNorm
/-- In the concrete Euclidean matrix norm, the original Wigner input satisfies
‖X_N,r‖ ≺ 1. The norm is the L2 operator norm, not the default entrywise norm. -/
theorem operatorNorm_stochasticallyDominated (r : Fin k) :
    StochasticallyDominated μ (fun N ω => ‖W.X N r ω‖) (fun _ => 1) := by
  refine ⟨Filter.Eventually.of_forall (fun _ => zero_lt_one),?_⟩
  intro ε D hε hD
  filter_upwards [W.eventually_l2ActionBound_probability ε D hε hD,
    eventually_ge_atTop 1] with N hN hn
  apply le_trans (measure_mono ?_) (hN r)
  intro ω hω hb
  have hp : 0≤(N:ℝ)^ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb' := opNorm_le_of_l2ActionBound _ hp hb
  exact (not_lt_of_ge hb') (by simpa only [abs_of_nonneg (norm_nonneg _),mul_one] using hω)
end OperatorNorm

end WignerInput
end PolynomialWigner
