import PolynomialWigner_Paper.PairGood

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

def Joint (W : WignerInput k β Ω μ) {Q : Pencil k d} (D : DysonData Q)
    (E r h C R : ℝ) : Prop :=
  ∀ γ ε : ℝ, 0 < γ → γ ≤ 1 → 0 < ε → ∃ G, HighProbability μ G ∧
    ∀ᶠ N : ℕ in atTop, ∀ ω ∈ G N, (∀ i, ‖W.X N i ω‖ ≤ R) ∧
      Good D E r h γ C ((N:ℝ)^ε) (fun i => W.X N i ω)

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
include hr in
theorem stripControl : ∃ a h K, TwoPoint (S.fockSchurRealization hp).dysonData E a h K := by
  let U := S.fockSchurRealization hp
  obtain ⟨a,h,_,_,hc⟩ := uniformControl hr U.upperHolomorphic U.imaginary_posSemidef
  exact ⟨a,h,assembleTwoPoint hc (fun z hz => (U.analyticAt_M z hz).differentiableAt)⟩
end

include hr in
theorem twoEvent :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r h K L C R : ℝ, TwoPoint D E r h K ∧ 0 < L ∧ 1 ≤ C ∧
      (∀ z : ℂ, |z.re-E| ≤ r → z.im ≠ 0 → ‖D.M z‖ ≤ L) ∧ Joint W D E r h C R := by
  let U := S.fockSchurRealization hp
  let D := U.dysonData
  obtain ⟨a,h,K,hK⟩ := stripControl S hp E hr
  obtain ⟨t,L,ht,hL,hm⟩ := signedStripBound D E hr.1.1
  obtain ⟨u,R,C,hu,_,hC,hp0⟩ := priorEvent S hp W E hr.1.1
  obtain ⟨v,hv,h1⟩ := oneLaw S hp W E hr.1.1
  obtain ⟨s,J,hs,_,h2⟩ := sourceEvent S hp W E hr.1.1
  let r := min (min a t) (min u (min v s))
  have hpos : 0 < r := lt_min (lt_min hK.valid.1 ht) (lt_min hu (lt_min hv hs))
  have h₁ : r ≤ a ∧ r ≤ t := le_min_iff.mp (min_le_left _ _)
  have h₂ : r ≤ u ∧ r ≤ min v s := le_min_iff.mp (min_le_right _ _)
  have h₃ := le_min_iff.mp h₂.2
  have H := hK.shrink hpos h₁.1
  have hm' : ∀ z : ℂ, |z.re-E| ≤ r → z.im ≠ 0 → ‖D.M z‖ ≤ L :=
    fun z hz => hm z (hz.trans h₁.2)
  refine ⟨r,h,K,L,C,R,H,hL,hC,hm',?_⟩
  intro γ ε hg hg' he
  obtain ⟨G,hG,hgG⟩ := hp0 γ hg hg'
  obtain ⟨F,hF,hF',hf⟩ := h1 γ (ε/2) hg hg' (by positivity)
  obtain ⟨A,hA,ha⟩ := h2 γ (ε/2) hg hg' (by positivity)
  refine ⟨_,(hG.inter (H:=F) ⟨hF,hF'⟩).inter hA,?_⟩
  filter_upwards [eventually_nat_rpow_mul_constant_le (by linarith : ε/2 < ε)
    (pairCost P L (blockConstant (Fintype.card κ)*C) J K),eventually_ge_atTop 1] with N hN hn
  rintro ω ⟨⟨hω,hω'⟩,hω''⟩
  obtain ⟨hn',hx,ht'⟩ := hgG N ω hω
  refine ⟨hx,makeGood (S.realizes hp) H _ (W.hermitian N · ω) hn' (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith : ε/2 ≤ ε))
    hN hm' (fun z hz => ht' z (hz.trans h₂.1))
    (fun z hz hl hh => (hf N ω hω' z (hz.trans h₃.1) hl hh).2) ?_⟩
  exact fun z w hz => ha N hn' ω hω'' z w (hz.weaken h₃.2 H.valid.2.2.1)

omit [IsProbabilityMeasure μ] in
theorem Joint.law {W : WignerInput k β Ω μ} {Q : Pencil k d} {D : DysonData Q}
    {E r h C R : ℝ} (H : Joint W D E r h C R) : TwoLaw W D E r h := by
  intro γ ε s hg hg' he hs
  obtain ⟨G,hG,h⟩ := H γ ε hg hg'.le he
  filter_upwards [hG.2 s hs,h] with N hn h'
  refine le_trans (measure_mono ?_) hn
  rintro ω ⟨z,w,hz,A,T,hA,hT,ht⟩ hω
  have hl := (h' ω hω).2.second z w hz A T hA hT
  rw [psi,← mul_div_assoc,mul_one] at hl
  exact not_lt_of_ge hl ht

include hr in
theorem twoLaw :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r h, ValidStrip D E r h ∧ TwoLaw W D E r h := by
  obtain ⟨r,h,_,_,_,_,H,_,_,_,G⟩ := twoEvent S hp W E hr
  exact ⟨r,h,H.valid,G.law⟩

#print axioms twoLaw
end PolynomialWigner.Paper45
