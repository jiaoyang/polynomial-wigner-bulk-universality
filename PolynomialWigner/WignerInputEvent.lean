import PolynomialWigner.WignerPolynomialNorm

/-! Measurable simultaneous input operator events with overwhelming tails. -/
noncomputable section
open scoped BigOperators ENNReal Matrix.L2OpNorm
open MeasureTheory Filter
namespace PolynomialWigner
local instance inputEventMatrixMeasurableSpace {m n R : Type*} [MeasurableSpace R] : MeasurableSpace (Matrix m n R) :=
  inferInstanceAs (MeasurableSpace (m → n → R))
local instance inputEventMatrixBorelSpace {m n : Type*} [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

omit [IsProbabilityMeasure μ] in
theorem measurable_operatorNorm (N : ℕ) (r : Fin k) : Measurable (fun ω=>‖W.X N r ω‖) :=
  (measurable_norm : Measurable (fun A : Matrix (Fin N) (Fin N) ℂ=>‖A‖)).comp
    (measurable_pi_lambda _ (fun i=>measurable_pi_lambda _ (fun j=>W.measurable_entry N r i j)))

def inputL2Cutoff (δ : ℝ) (N : ℕ) : ℝ := max 1 ((N:ℝ)^δ)

def inputL2Event (δ : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀r,L2ActionBound (W.X N r ω) (inputL2Cutoff δ N)}

omit [IsProbabilityMeasure μ] in
theorem measurableSet_inputL2Event (δ : ℝ) (N : ℕ) : MeasurableSet (W.inputL2Event δ N) := by
  have he : W.inputL2Event δ N={ω | ∀r,‖W.X N r ω‖≤ inputL2Cutoff δ N} := by
    ext ω
    apply forall_congr'
    intro r
    constructor
    · exact opNorm_le_of_l2ActionBound _ (zero_le_one.trans (le_max_left _ _))
    · intro h
      exact (l2ActionBound_opNorm _).mono (norm_nonneg _) h
  rw [he]
  have hs : {ω | ∀r,‖W.X N r ω‖≤ inputL2Cutoff δ N}=
      ⋂r : Fin k,{ω | ‖W.X N r ω‖≤ inputL2Cutoff δ N} := by ext ω; simp
  rw [hs]
  exact MeasurableSet.iInter
    (fun r=>measurableSet_le (W.measurable_operatorNorm N r) (measurable_const (a:=inputL2Cutoff δ N)))

theorem inputL2Event_tail (δ : ℝ) (hδ : 0<δ) :
    ∀q : ℕ,∀ᶠ N in atTop, μ (W.inputL2Event δ N)ᶜ≤ENNReal.ofReal (((N:ℝ)^q)⁻¹) := by
  intro q
  filter_upwards [W.eventually_uniform_l2ActionBound_probability δ (q+1) hδ (by positivity),
    eventually_ge_atTop 1] with N ht hN
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hnpos : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hc : inputL2Cutoff δ N=(N:ℝ)^δ := max_eq_right (Real.one_le_rpow hn1 hδ.le)
  have he : (W.inputL2Event δ N)ᶜ={ω | ∃r,¬L2ActionBound (W.X N r ω) ((N:ℝ)^δ)} := by
    ext ω
    simp only [inputL2Event,Set.mem_compl_iff,Set.mem_setOf_eq,not_forall,hc]
  rw [he]
  apply ht.trans
  apply ENNReal.ofReal_le_ofReal
  rw [←Real.rpow_natCast,←Real.rpow_neg hnpos.le]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

end WignerInput
end PolynomialWigner
