import PolynomialWigner.OverlapCoefficientApproximation
import PolynomialWigner.StochasticClosure

/-! The stochastic conclusion of Lemma 4.5 from microscopic matrix
decomposition, using the exact quadratic identity and fixed matrix norms. -/
noncomputable section
open scoped BigOperators
open Filter MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

def quadraticErrorBound (K J U P : Matrix α α ℂ) (L : ι → Matrix α α ℂ)
    (s δ : ℂ) (r : ℝ) : ℝ :=
  ‖δ‖*((Fintype.card α:ℝ)^2*‖J‖)*(‖U‖+‖P‖*‖s‖+r) +
    ((Fintype.card α:ℝ)^2*‖K‖+2*varianceTraceBound L*‖U‖)*r +
    (2*varianceTraceBound L*‖P‖)*‖s‖*r + varianceTraceBound L*r^2

theorem quadraticErrorBound_nonneg (K J U P : Matrix α α ℂ) (L : ι → Matrix α α ℂ)
    (s δ : ℂ) {r : ℝ} (hr : 0≤r) : 0≤quadraticErrorBound K J U P L s δ r := by
  unfold quadraticErrorBound
  have hc := varianceTraceBound_nonneg L
  positivity

/-- The exact scalar polynomial has a quadratic remainder in the matrix
error, with constants depending only on the fixed internal data. -/
theorem microscopic_quadratic_error_bound (K J U P R : Matrix α α ℂ)
    (L : ι → Matrix α α ℂ)
    (hplus : (K-varianceMap L (U+Complex.I • P))*(U+Complex.I • P)=1)
    (hminus : (K-varianceMap L (U+(-Complex.I) • P))*(U+(-Complex.I) • P)=1)
    (s δ : ℂ) :
    ‖quadraticDefect (Fintype.card α) (K-δ • J) (varianceMap L) (U+s • P+R) -
      Matrix.trace (varianceMap L P*P)*(s^2+1)‖≤
      quadraticErrorBound K J U P L s δ ‖R‖ := by
  have he := deterministic_quadratic_remainder K J U P R (varianceMap L)
    (varianceMap_trace_symmetry L) hplus hminus s δ
  have hd : quadraticDefect (Fintype.card α) (K-δ • J) (varianceMap L) (U+s • P+R) -
      Matrix.trace (varianceMap L P*P)*(s^2+1) =
      δ*Matrix.trace (J*(U+s • P+R)) +
      Matrix.trace ((-K+(2:ℂ) • varianceMap L (U+s • P))*R) +
      Matrix.trace (varianceMap L R*R) := by rw [he]; ring
  have hT : ‖U+s • P‖≤‖U‖+‖P‖*‖s‖ := by
    simpa only [norm_smul,mul_comm] using norm_add_le U (s • P)
  have hTR : ‖U+s • P+R‖≤‖U‖+‖P‖*‖s‖+‖R‖ :=
    (norm_add_le _ _).trans (add_le_add_right hT _)
  have hc := varianceTraceBound_nonneg L
  have hlin : ‖Matrix.trace ((-K+(2:ℂ) • varianceMap L (U+s • P))*R)‖≤
      (Fintype.card α:ℝ)^2*‖K‖*‖R‖ +
        2*varianceTraceBound L*(‖U‖+‖P‖*‖s‖)*‖R‖ := by
    simp only [add_mul,neg_mul,smul_mul_assoc,Matrix.trace_add,Matrix.trace_neg,
      Matrix.trace_smul,smul_eq_mul]
    apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply add_le_add (norm_trace_mul_entrywise_le K R)
    calc
      2*‖Matrix.trace (varianceMap L (U+s • P)*R)‖ ≤
          2*(varianceTraceBound L*‖U+s • P‖*‖R‖) := by
        gcongr
        exact norm_variance_trace_le L _ _
      _ = 2*varianceTraceBound L*‖U+s • P‖*‖R‖ := by ring
      _ ≤ _ := by gcongr
  rw [hd]
  apply ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans
  calc
    _ ≤ ‖δ‖*((Fintype.card α:ℝ)^2*‖J‖*(‖U‖+‖P‖*‖s‖+‖R‖)) +
        ((Fintype.card α:ℝ)^2*‖K‖*‖R‖+
          2*varianceTraceBound L*(‖U‖+‖P‖*‖s‖)*‖R‖) +
        varianceTraceBound L*‖R‖*‖R‖ := by
      apply add_le_add _ (norm_variance_trace_le L R R)
      apply add_le_add _ hlin
      rw [norm_mul]
      gcongr
      exact (norm_trace_mul_entrywise_le J _).trans (by gcongr)
    _ = _ := by unfold quadraticErrorBound; ring

/-- Quantitative quadratic approximation at every vanishing scale a≤1.
Only the scalar parameter and the matrix remainder require stochastic input. -/
theorem microscopic_quadratic_error_stochasticallyDominated
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (K J U P : Matrix α α ℂ) (L : ι → Matrix α α ℂ)
    (hplus : (K-varianceMap L (U+Complex.I • P))*(U+Complex.I • P)=1)
    (hminus : (K-varianceMap L (U+(-Complex.I) • P))*(U+(-Complex.I) • P)=1)
    (R : ℕ → Ω → Matrix α α ℂ) (s δ : ℕ → Ω → ℂ) (a : ℕ → ℝ)
    (ha : ∀ᶠ N in atTop, a N≤1)
    (hR : StochasticallyDominated μ (fun N ω => ‖R N ω‖) a)
    (hs : StochasticallyDominated μ (fun N ω => ‖s N ω‖) (fun _ => 1))
    (hδ : StochasticallyDominated μ (fun N ω => ‖δ N ω‖) a) :
    StochasticallyDominated μ (fun N ω =>
      ‖quadraticDefect (Fintype.card α) (K-δ N ω • J) (varianceMap L)
        (U+s N ω • P+R N ω)-Matrix.trace (varianceMap L P*P)*((s N ω)^2+1)‖) a := by
  have hRone : StochasticallyDominated μ (fun N ω => ‖R N ω‖) (fun _ => 1) :=
    hR.mono (Eventually.of_forall (fun _ _ => le_rfl)) ha
  have hT := ((stochasticallyDominated_const (μ:=μ) ‖U‖).add_one_scale
    (hs.const_mul ‖P‖)).add_one_scale hRone
  have h1 : StochasticallyDominated μ (fun N ω =>
      ‖δ N ω‖*((Fintype.card α:ℝ)^2*‖J‖)*(‖U‖+‖P‖*‖s N ω‖+‖R N ω‖)) a := by
    convert (hδ.mul hT).const_mul ((Fintype.card α:ℝ)^2*‖J‖) using 1
    · funext N ω
      ring
    · funext N
      simp
  have h2 := hR.const_mul ((Fintype.card α:ℝ)^2*‖K‖+2*varianceTraceBound L*‖U‖)
  have h3 : StochasticallyDominated μ (fun N ω =>
      (2*varianceTraceBound L*‖P‖)*‖s N ω‖*‖R N ω‖) a := by
    simpa only [one_mul,mul_assoc] using
      (hs.mul hR).const_mul (2*varianceTraceBound L*‖P‖)
  have hR2 : StochasticallyDominated μ (fun N ω => ‖R N ω‖^2) a := by
    apply (hR.pow 2).mono (Eventually.of_forall (fun _ _ => le_rfl))
    filter_upwards [ha,hR.1] with N haN hp
    nlinarith
  have hh := ((h1.add_same_scale h2).add_same_scale h3).add_same_scale
    (hR2.const_mul (varianceTraceBound L))
  apply hh.mono _ (Eventually.of_forall (fun _ => le_rfl))
  apply Eventually.of_forall
  intro N ω
  change |‖_‖|≤|quadraticErrorBound K J U P L (s N ω) (δ N ω) ‖R N ω‖|
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg
    (quadraticErrorBound_nonneg K J U P L _ _ (norm_nonneg _))]
  exact microscopic_quadratic_error_bound K J U P (R N ω) L hplus hminus (s N ω) (δ N ω)

end PolynomialWigner
