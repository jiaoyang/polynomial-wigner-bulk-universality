import PolynomialWigner_Paper.SDControl
import PolynomialWigner_Paper.MeanCombine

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


variable {n : ℕ}

omit [IsProbabilityMeasure μ] in
include S in
theorem sdMeasurable (hn : 0 < N) (w : ℂ) (hw : w.im ≠ 0) (v : Fin n → ℂ)
    (hv : ∀ j, (v j).im ≠ 0) : Measurable (sdAt P hp W E b N w v) := by
  have h := rawMeasurable S hp W E (b:=b) (N:=N) w v
  have he : sdAt P hp W E b N w v = rawSD P W E b N w v - diagAt P W E b N w v := by
    funext ω
    exact eq_sub_of_add_eq (sdIdentity S hp W E hn w hw v hv ω).symm
  rw [he]
  exact h.1.sub h.2

include hr in
/-- Proposition 6.4. The expectation contains the uncorrected finite sum,
including the product with each auxiliary factor omitted in turn. -/
theorem schwingerDyson (hreal : β = .one → RealCoefficients p) (n : ℕ)
    (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0) (c : ℝ) (hc : c < 1/2) :
    ∀ᶠ N in atTop, ∀ w ∈ T, ∀ v : Fin n → ℂ, (∀ j, v j ∈ T) →
      Integrable (sdAt P hp W E b N w v) μ ∧
      ‖∫ ω, sdAt P hp W E b N w v ω ∂μ‖ ≤ 3*(N:ℝ)^(-c) := by
  let m := ((n+3:ℕ):ℝ)
  let ξ := 1/(20*m)
  have hm : 3 ≤ m := by unfold m; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hm' : 0 < m := by linarith
  have hx : 0 < ξ := by unfold ξ; positivity
  have hx' : ξ < 1/10 := (div_lt_iff₀ (by positivity : 0 < 20*m)).mpr (by linarith)
  have hy : ξ*m-1 < -c := by
    have he : ξ*m = 1/20 := by unfold ξ; field_simp; ring
    linarith
  obtain ⟨A,D,hA,hD,s,G,hG,g⟩ := sdControl S hp W E hr n T ht hoff hx hx'
  filter_upwards [g,constantTail W hG hA s,correctedUniform (n:=n) S hp W E hr hreal T ht hoff c hc,
    growPower hy D,eventually_gt_atTop 0] with N a htail h hsmall hn w hw v hv
  have hd := (rawMeasurable S hp W E (b:=b) (N:=N) w v).2
  obtain ⟨hd1,_,hd2⟩ := a w hw v hv
  obtain ⟨hi,he⟩ := htail _ hd hd1 (D*(N:ℝ)^(ξ*m-1)) (by positivity) hd2
  have hid : sdAt P hp W E b N w v = rawSD P W E b N w v - diagAt P W E b N w v := by
    funext ω
    exact eq_sub_of_add_eq (sdIdentity S hp W E hn w (hoff w hw) v (fun j => hoff _ (hv j)) ω).symm
  obtain ⟨hi',he'⟩ := h w hw v hv
  rw [hid]
  simp only [Pi.sub_apply,integral_sub hi' hi]
  have hh : (N:ℝ)⁻¹ ≤ (N:ℝ)^(-c) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  refine ⟨hi'.sub hi, (norm_sub_le _ _).trans ((add_le_add he' he).trans ?_)⟩
  linarith

#print axioms schwingerDyson
end PolynomialWigner.Paper45
