import PolynomialWigner_Paper.MeanCombine
import PolynomialWigner_Paper.DualRest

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
theorem TwoLaw.shrink {W : WignerInput k β Ω μ} {Q : Pencil k d} {D : DysonData Q}
    {E r h t : ℝ} (H : TwoLaw W D E r h) (ht : t ≤ r) : TwoLaw W D E t h := by
  intro γ ε s hg hg' he hs
  filter_upwards [H γ ε s hg hg' he hs] with N hn
  refine le_trans (measure_mono ?_) hn
  rintro ω ⟨z,w,hz,ha⟩
  exact ⟨z,w,hz.weaken ht le_rfl,ha⟩

include hr in
theorem meanStrip :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r h K, TwoPoint D E r h K ∧ TwoLaw W D E r h ∧ MeanLaw W D E r h := by
  let D := (S.fockSchurRealization hp).dysonData
  obtain ⟨r,h,K,L,C,R,H,hl,hc,hm,hj⟩ := twoEvent S hp W E hr
  obtain ⟨F,hf,hs⟩ := regularHS S hp W H hj hc
  obtain ⟨u,hu,hi⟩ := momentIdentity S hp W E hr.1.1
  have ht := lt_min H.valid.1 hu
  have hk := H.positive
  have hsmall := H.valid.2.2.1
  refine ⟨min r u,h,K,H.shrink ht (min_le_left _ _),
    hj.law.shrink (min_le_left _ _),?_⟩
  intro γ ξ hg hg' hξ
  obtain ⟨V,hv,hv'⟩ := W.diagonalVarianceProfile_uniform_bound
  let M := spectralCap P E r (K*L)
  have hM : K*L ≤ M := le_max_left _ _
  have hm0 := (mul_pos hk hl).le.trans hM
  obtain ⟨G,hG,h⟩ := hs γ (ξ/2) hg hg'.le (by positivity)
  obtain ⟨J,hJ,hI⟩ := hi γ hg hg'.le M 0 0 1
  obtain ⟨b₁,hb₁,s₁,h₁⟩ := restRough W S hp K M
  obtain ⟨b₂,hb₂,s₂,h₂⟩ := leadingRough W S hp M V hv hv' 0 0
  let Q := correctionCost P C M V * Real.sqrt F
  have hQ : 0 ≤ Q := mul_nonneg (correctionNonneg P hc hm0 hv) (Real.sqrt_nonneg _)
  have hR := restNonneg P hl hk
  refine ⟨restCost P L K + Q + 2*J + 4,by positivity,?_⟩
  filter_upwards [h,hI,constantTail W hG hb₁ s₁,constantTail W hG hb₂ s₂,
    eventually_gt_atTop 0] with N hgood h0 hrest hlead hn
  intro z w a A U T ha hu' ht'
  have ar := a.weaken (min_le_left r u) le_rfl
  have au := a.weaken (min_le_right r u) hsmall
  have hη := a.heightPos
  have hnη := heightScale hn hg.le a.2.2.2.2.1
  have hz := au.band.small₁
  have hw := au.band.small₂
  have hz0 := a.band.left
  have hw0 := a.band.right
  have hK := H.regularNorm ar.band ha ht'
  obtain ⟨Z,hZ,hZ'⟩ := dualSolve H ar.band hu'
  let B := Z*D.M z
  have hL := hm z ar.2.1 hz0
  have hB : ‖B‖ ≤ M := (prodNorm hZ' hL).trans hM
  have hcap : ‖P.constant z‖ ≤ M := constantCap P (K*L) z ar.2.1 hz
  let x := (N:ℝ)^(ξ/2)
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hx' := zero_le_one.trans hx
  have ht0 := rates hn hη au.heightLe
  have hr0 := ht0.pos
  have hrest' := hrest _ (restMeas W (S.realizes hp) hz0 hw0 A T U B)
    (h₁ N hn z w hnη hz hw hcap A T U B ha.1 hK hu'.1 hB)
    (restCost P L K*x^2*threeRates N (height z w)) (by positivity)
    (fun ω hω => (hgood ω hω).toGood.restBound W (S.realizes hp) H ar hx hl hL ha ht' hZ hZ')
  have hlead' := hlead _ (leadingMeas W P z w A B (S.realizes hp) hz0 hw0 0 0 hn)
    (h₂ N hn z w hnη hz hw hcap A B ha.1 hB)
    (Q*x*threeRates N (height z w)) (by positivity)
    (fun ω hω => (hgood ω hω).correctionBound W ar hf hx hv (hv' N hn) ha hB)
  have hy : Integrable (Yobs W P N z w A B) μ := by
    apply (integrable_norm_iff (observableMeasurable W P (S.realizes hp)
      hz0 hw0 A B).aestronglyMeasurable).mp
    simpa only [pow_one] using observablePowers W S hp hn hnη hz hw hcap ha.1 hB 1
  have hh := combineMean W hR hQ hJ hx ht0 hy hrest' hlead'.2 (h0 z w au A B ha.1 hB).2
  have heq : x^2 = (N:ℝ)^ξ := by
    rw [sq,← Real.rpow_add (by positivity : 0 < (N:ℝ)),add_halves]
  rw [heq] at hh
  exact hh

include hr in
theorem regularMean :
    let D := (S.fockSchurRealization hp).dysonData
    ∃ r h, ValidStrip D E r h ∧ TwoLaw W D E r h ∧ MeanLaw W D E r h := by
  obtain ⟨r,h,_,H,h2,h3⟩ := meanStrip S hp W E hr
  exact ⟨r,h,H.valid,h2,h3⟩

omit [IsProbabilityMeasure μ] in
theorem pairTarget : PairTarget S hp W E := by
  intro hμ _ _ h
  obtain ⟨_,hr⟩ := h
  exact regularMean S hp W E hr

#print axioms regularMean
#print axioms pairTarget
end PolynomialWigner.Paper45
