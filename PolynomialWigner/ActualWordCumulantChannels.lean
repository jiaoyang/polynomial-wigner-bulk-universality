import PolynomialWigner.ActualScaledCuts
import PolynomialWigner.ActualCutBudget
import PolynomialWigner.CumulantChannelMoments

/-! Genuine higher-cumulant channels from ordinary pair and triple word bounds. -/
noncomputable section
open scoped BigOperators
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The regular pair energy gives the Hilbert--Schmidt scale needed by the
third-cumulant parity cancellation. -/
theorem regular_pair_sqrt_energy {k d N : ℕ} (P : Pencil k d) (T : TwoResolventTraceData d)
    (z : EntryIndex k N → ℂ) (M η Z Q₂ E₂ Q₃ E₃ n : ℝ)
    (h : RegularWordCutBounds P T z M η Z Q₂ E₂ Q₃ E₃)
    (hn : 0 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hZ : 0 ≤ Z) (hE₂ : 0 ≤ E₂) :
    Real.sqrt (physicalBlockEnergy (P.physicalTwoResolvent T.zs T.zt (hermitianMatricesFromEntries z) T.Ba)) ≤
      Real.sqrt E₂*n/η*Real.sqrt Z := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.pair_energy.trans_eq ?_⟩
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hZ,Real.sq_sqrt hE₂,hnN]
  ring

/-- A genuine nonlinear entry-cumulant term satisfies the article's two
high-moment channels solely from ordinary word inputs. -/
theorem actual_entry_channel_of_word_bounds {k d N L : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m : ℕ)
    (φ : InternalMatrix d →L[ℂ] ℂ) (q : ℕ × ℕ) (z : EntryIndex k N → ℂ)
    (κ : EntryIndex k N × Bool → ℂ) (B : ℕ × ℕ → ℝ)
    (n η Z M K Q₂ E₂ Q₃ E₃ CG C : ℝ)
    (hq : 2 ≤ q.1+q.2) (hqL : q.1+q.2 ≤ L)
    (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hηone : η ≤ 1)
    (hZ : 1 ≤ Z) (hM : 0 ≤ M) (hK : 0 ≤ K) (hQ₂ : 0 ≤ Q₂) (hE₂ : 0 ≤ E₂) (hCG : 0 ≤ CG)
    (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hwords : ∀ S ∈ T::l, RegularWordCutBounds P S z M η Z Q₂ E₂ Q₃ E₃)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (htrace : ∀ S ∈ T::l, ‖S.matrixValue P (hermitianMatricesFromEntries z)‖ ≤ Z)
    (hweak : 1 ≤ n^3*η^2)
    (hbudget : ActualCutBudget k d L M K ‖φ‖ Q₂ E₂ Q₃ E₃ CG C B)
    (hκ : ∀ v, ‖κ v‖ ≤ C/n^(q.1+q.2+1)) :
    ‖∑ v, κ v*actualEntryMomentDerivative P p hP T l m (normalizedPhysicalTraceFunctional N φ) v q z‖ ≤
      (((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(l.length : ℝ))^m)*C^(2*m+4)*
        (Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3)) := by
  have hT := hwords T List.mem_cons_self
  apply actual_entry_derivative_channel_bound P p hP T l m φ q z κ n η Z C hq hn hη hZ
    hbudget.one hweak hκ htrace
  · intro r hr
    exact actualCoefficientDerivative_square_scale P p hP T φ r z n η Z M K Q₂ E₂ Q₃ E₃ C
      hn hnN hη (zero_le_one.trans hZ) hM hK hKs hT hbudget.coefficient_initial
      (hbudget.coefficient_square r (hr.trans hqL))
  · intro r hr v
    exact actualCoefficientDerivative_max_scale P p hP T φ r z n η Z M K Q₂ E₂ Q₃ E₃ C
      hnN hη hM hK hKs hT (hbudget.coefficient_max r (hr.trans hqL)) v
  · intro S hS r hr hr0
    exact actualTraceDerivative_square_scale P p hP S r hr0 z n η Z M K Q₂ E₂ Q₃ E₃ C
      hn hnN hη (zero_le_one.trans hZ) hM hK hQ₂ hKs (hwords S hS) hbudget.trace_initial
      (fun u hu => hbudget.trace_square u (by omega))
  · intro S hS r hr hr0 v
    exact actualTraceDerivative_max_scale P p hP S r hr0 z n η Z M K Q₂ E₂ Q₃ E₃ C
      hnN hη hM hK hKs (hwords S hS) (fun u hu => hbudget.trace_max u (by omega)) v
  · intro r hr
    have hh := P.entryCoefficientDerivative_no_factor_common_constant p hP T.zs T.zt T.hs T.ht T.Ba φ r
      (by omega) z κ C M K CG (Real.sqrt E₂) n η Z (zero_le_one.trans hbudget.one)
      hM hK hCG (Real.sqrt_nonneg _) hn hnN.symm hη hηone hKs
      (by simpa only [hr] using hκ) hT.single hGo
      (regular_pair_sqrt_energy P T z M η Z Q₂ E₂ Q₃ E₃ n hT (zero_le_one.trans hn) hnN hη
        (zero_le_one.trans hZ) hE₂) (hbudget.no_factor r (by omega))
    exact hh

/-- The finite combinatorial cost of summing all nonlinear cumulant orders. -/
def nonlinearCutConstant (m length L : ℕ) (C : ℝ) : ℝ :=
  ∑ q ∈ cumulantNonlinearOrders L,
    (((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(length : ℝ))^m)*C^(2*m+4)

theorem nonlinearCutConstant_nonneg (m length L : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    0 ≤ nonlinearCutConstant m length L C := by
  unfold nonlinearCutConstant
  apply Finset.sum_nonneg
  intro q hq
  positivity

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual complete higher-cumulant observable obeys (3.60) pointwise.
Cumulants are those of the original Wigner entry law, and every derivative
is the canonical derivative of the true resolvent/high-moment expression. -/
theorem actualHigherCumulantTuple_of_word_bounds {d N L : ℕ}
    (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m : ℕ)
    (φ : InternalMatrix d →L[ℂ] ℂ) (z : EntryIndex k N → ℂ)
    (n η Z M K Q₂ E₂ Q₃ E₃ CG C : ℝ)
    (hN : 0 < N) (hn : 1 ≤ n) (hnN : n^2=(N : ℝ)) (hη : 0 < η) (hηone : η ≤ 1)
    (hZ : 1 ≤ Z) (hM : 0 ≤ M) (hK : 0 ≤ K) (hQ₂ : 0 ≤ Q₂) (hE₂ : 0 ≤ E₂) (hCG : 0 ≤ CG)
    (hKs : ∀ r, ‖P.K r‖ ≤ K)
    (hwords : ∀ S ∈ T::l, RegularWordCutBounds P S z M η Z Q₂ E₂ Q₃ E₃)
    (hGo : ∀ (s : Bool) i j, i ≠ j → ‖P.physicalResolvent (if s then T.zt else T.zs)
      (hermitianMatricesFromEntries z) i j‖ ≤ CG/(n*Real.sqrt η))
    (htrace : ∀ S ∈ T::l, ‖S.matrixValue P (hermitianMatricesFromEntries z)‖ ≤ Z)
    (hweak : 1 ≤ n^3*η^2)
    (hbudget : ActualCutBudget k d L M K ‖φ‖ Q₂ E₂ Q₃ E₃ CG C W.entryCumulantBudget) :
    ‖W.actualHigherCumulantTuple P p hP T l m L (normalizedPhysicalTraceFunctional N φ) z‖ ≤
      nonlinearCutConstant m l.length L C*
        (Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3)) := by
  have hsqrt : Real.sqrt (N : ℝ)=n := by rw [←hnN,Real.sqrt_sq (zero_le_one.trans hn)]
  have hq (q : ℕ × ℕ) (hq : q ∈ cumulantNonlinearOrders L) :
      2 ≤ q.1+q.2 ∧ q.1+q.2 ≤ L := by
    simp only [cumulantNonlinearOrders,Finset.mem_filter,cumulantTotalOrders,mem_cumulantRectangle] at hq
    omega
  have hb (q : ℕ × ℕ) (hq' : q ∈ cumulantNonlinearOrders L) :=
    actual_entry_channel_of_word_bounds P p hP T l m φ q z
      (fun v => W.entryCumulantCoefficient N v.1 v.2 q) W.entryCumulantBudget n η Z M K Q₂ E₂ Q₃ E₃ CG C
      (hq q hq').1 (hq q hq').2 hn hnN hη hηone hZ hM hK hQ₂ hE₂ hCG hKs hwords hGo htrace hweak hbudget
  unfold actualHigherCumulantTuple
  rw [Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ cumulantNonlinearOrders L,
      (((2*m+2 : ℕ) : ℝ)^(q.1+q.2)*(1+(l.length : ℝ))^m)*C^(2*m+4)*
        (Real.sqrt Z*Z^(2*m+1)/(n^2*η*Real.sqrt η)+Z^(2*m+1)/(n^4*η^3)) := by
      apply Finset.sum_le_sum
      intro q hq'
      apply hb q hq'
      intro v
      apply (W.entryCumulantCoefficient_bound N hN v.1 v.2 q).trans
      rw [hsqrt]
      simpa only [div_eq_mul_inv,inv_pow,mul_comm] using
        mul_le_mul_of_nonneg_left (hbudget.cumulant q (hq q hq').2)
          (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hn)) (q.1+q.2+1))
    _ = _ := by rw [←Finset.sum_mul]; rfl

end WignerInput
end PolynomialWigner
