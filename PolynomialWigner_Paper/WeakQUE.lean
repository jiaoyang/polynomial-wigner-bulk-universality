import PolynomialWigner_Paper.WindowMean

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000

omit [IsProbabilityMeasure μ] in
theorem extendPower {a : ℕ → ℝ} {e : ℝ}
    (h : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ N in atTop, a N ≤ L*(N:ℝ)^e) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N : ℕ, 0 < N → a N ≤ L*(N:ℝ)^e := by
  obtain ⟨L,hl,ht⟩ := h
  obtain ⟨n,hn⟩ := eventually_atTop.1 ht
  let C := ∑ i ∈ Finset.range n, |a i / (i:ℝ)^e|
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨L+C,by positivity,?_⟩
  intro N hN
  have hp : 0 < (N:ℝ)^e := by positivity
  rcases le_or_gt n N with hh|hh
  · exact (hn N hh).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) hp.le)
  apply (div_le_iff₀ hp).mp
  exact (le_abs_self _).trans ((Finset.single_le_sum (f:=fun i : ℕ => |a i / (i:ℝ)^e|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hh)).trans (le_add_of_nonneg_left hl))

include hr in
theorem weakQUE :
    (∀ N, Integrable (actualError S hp W E b.P N) μ) ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      (∫ ω, actualError S hp W E b.P N ω ∂μ) ≤ C * (N:ℝ)^(-(1:ℝ)/5+ξ) :=
  ⟨actualErrorInt S hp W E b.P, fun ξ hx => extendPower (windowMean S hp W E hr ξ hx)⟩

omit [IsProbabilityMeasure μ] in
theorem weakQUETarget : WeakQUETarget S hp W E := by
  intro hμ _ _ b hb hp'
  exact weakQUE S hp W E (b:=b) ⟨hb,hp'⟩

#print axioms weakQUE
#print axioms weakQUETarget
end PolynomialWigner.Paper45
