import PolynomialWigner.DenominatorRayGeometry

/-! The actual CMS expansion has no branch with a denominator sign opposite
to its half-plane. This uses the proved expectation growth, polynomial
exponential separation, and actual linear independence of the CMS branches. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter Asymptotics
namespace PolynomialWigner
open CMS

set_option maxHeartbeats 800000 in
 theorem expectedEntireRatio_wrong_denominator_relation {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {b : ℝ} (hb : 0<b)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (σ : Fin (q+q) → Sign) (c : (Fin (q+q) → Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑τ, c τ*originalBranch (n:=q) (m:=q) τ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ))
    {z : Point (q+q)} (hz : z ∈ OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ)
    (hheight : ∀j, 1≤|(z j).im|) (a : Fin q) :
    (∑τ ∈ Finset.univ.filter (fun τ => τ (Fin.natAdd q a)≠σ (Fin.natAdd q a)),
      c τ*originalBranch (n:=q) (m:=q) τ z)=0 := by
  classical
  let k := Fin.natAdd q a
  let η := σ k
  let z₀ : Point (q+q) := Function.update z k ((z k).re:ℂ)
  let v := verticalCoordinateDirection k η
  let P := coordinateSignPolynomial (n:=q) (m:=q) c z₀ k η false
  let Q := coordinateSignPolynomial (n:=q) (m:=q) c z₀ k η true
  let W := affineVandermondePolynomial z₀ v
  let F : ℝ → ℂ := fun R => ∑τ, c τ*clearedOriginalBranch (n:=q) (m:=q) τ (denominatorRay z a η R)
  have hline R : denominatorRay z a η R=affinePoint z₀ v (R:ℂ) := denominatorRay_eq_affine z a η R
  have hF : ∀ᶠ R in atTop,
      F R=vandermonde (denominatorRay z a η R)*expectedEntireRatioFunction ν (denominatorRay z a η R) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hr := denominatorRay_mem_chamber hz a hR
    rw [hexp hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [mul_left_comm,vandermonde_mul_originalBranch τ (orderedMixedDomain_collisionFree hr)]
  obtain ⟨K,g,hg,hgrowth⟩ := expectedEntireRatio_denominatorRay_growth ν hh hb he z a η hheight
  have hP : P=0 := by
    apply growing_polynomial_coefficient_eq_zero_of_growth P Q W F K hg
    · exact Eventually.of_forall (fun R => by
        dsimp [F,P,Q]
        rw [hline,clearedOriginal_sum_vertical]
        simp only [← Complex.ofReal_neg,← Complex.ofReal_exp])
    · filter_upwards [hF,hgrowth] with R hf hgR
      rw [hf,norm_mul]
      have hw : W.eval (R:ℂ)=vandermonde (denominatorRay z a η R) := by
        rw [hline]
        exact eval_affineVandermondePolynomial z₀ v (R:ℂ)
      rw [hw]
      nlinarith [norm_nonneg (vandermonde (denominatorRay z a η R)),
        mul_le_mul_of_nonneg_left hgR (norm_nonneg (vandermonde (denominatorRay z a η R)))]
  have hwrong : (∑τ ∈ Finset.univ.filter (fun τ => τ k≠η),
      c τ*clearedOriginalBranch (n:=q) (m:=q) τ z)=0 := by
    have ht := clearedOriginal_wrong_sum_vertical (n:=q) (m:=q) c z₀ k η
      ((|(z k).im|:ℝ):ℂ)
    have hrestore : affinePoint z₀ v ((|(z k).im|:ℝ):ℂ)=z := by
      rw [← hline]
      exact denominatorRay_restore hz a
    rw [hrestore] at ht
    change _=Complex.exp _*P.eval _ at ht
    simpa only [hP,Polynomial.eval_zero,mul_zero] using ht
  apply mul_left_cancel₀ (vandermonde_ne_zero (orderedMixedDomain_collisionFree hz))
  rw [mul_zero,Finset.mul_sum]
  convert hwrong using 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [mul_left_comm,vandermonde_mul_originalBranch τ (orderedMixedDomain_collisionFree hz)]

/-- A nonempty open part of each denominator chamber with all parameters
away from the real axis. It is sufficient for actual basis independence. -/
def highDenominatorChamber {q : ℕ} (σ : Fin (q+q) → Sign) : Set (Point (q+q)) :=
  OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ ∩ {z | ∀j, 1 < |(z j).im|}

theorem highDenominatorChamber_isOpen {q : ℕ} (σ : Fin (q+q) → Sign) :
    IsOpen (highDenominatorChamber σ) := by
  apply (orderedMixedDomain_isOpen _ _ _).inter
  have he : {z : Point (q+q) | ∀j, 1 < |(z j).im|}=⋂j, {z | 1 < |(z j).im|} := by ext z; simp
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply j)).abs

theorem highDenominatorChamber_nonempty {q : ℕ} (σ : Fin (q+q) → Sign) :
    (highDenominatorChamber σ).Nonempty := by
  let z : Point (q+q) := fun j => (j.val:ℂ)+2*Complex.I*signValue (σ j)
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · intro i j hij
    have hi : (z i).re=(i.val:ℝ) := by cases hs : σ i <;> simp [z,hs,signValue]
    have hj : (z j).re=(j.val:ℝ) := by cases hs : σ j <;> simp [z,hs,signValue]
    rw [hi,hj]
    exact_mod_cast hij
  · intro j _
    cases hs : σ j <;> simp [z,hs,signValue]
  · intro j
    cases hs : σ j <;> norm_num [z,hs,signValue]

/-- Step 1 of coefficient selection, proved from the actual ratio observable:
a branch with any wrong denominator sign has zero coefficient. -/
theorem expectedEntireRatio_wrong_denominator_coefficient_eq_zero {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {b : ℝ} (hb : 0<b)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (σ : Fin (q+q) → Sign) (c : (Fin (q+q) → Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑τ, c τ*originalBranch (n:=q) (m:=q) τ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ))
    (a : Fin q) (τ : Fin (q+q) → Sign)
    (hwrong : τ (Fin.natAdd q a)≠σ (Fin.natAdd q a)) : c τ=0 := by
  classical
  let d : (Fin (q+q) → Sign) → ℂ := fun θ => if θ (Fin.natAdd q a)≠σ (Fin.natAdd q a) then c θ else 0
  have hind := linearIndependent_originalBranch_on_open (n:=q) (m:=q)
    (highDenominatorChamber σ) (highDenominatorChamber_isOpen σ) (highDenominatorChamber_nonempty σ)
    (fun z hz => orderedMixedDomain_collisionFree hz.1)
  have hzero : ∀θ, d θ=0 := by
    apply (Fintype.linearIndependent_iff.mp hind) d
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have hr := expectedEntireRatio_wrong_denominator_relation ν hh hb he σ c hexp z.property.1
      (fun j => (z.property.2 j).le) a
    simpa only [d,ite_mul,zero_mul,Finset.sum_filter] using hr
  simpa only [d,if_pos hwrong] using hzero τ

/-- The coefficient support needed by the remaining two selection steps. -/
theorem expectedEntireRatio_denominator_support {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {b : ℝ} (hb : 0<b)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (η : Fin q → Sign) (c : (Fin (q+q) → Sign) → ℂ)
    (hexp : Set.EqOn (expectedEntireRatioFunction ν)
      (fun z => ∑τ, c τ*originalBranch (n:=q) (m:=q) τ z)
      (OrderedMixedDomain (q+q) (ratioDenominatorIndices q) (Fin.append (fun _ => false) η))) :
    ∀ε θ : Fin q → Sign, θ≠η → c (Fin.append ε θ)=0 := by
  intro ε θ hne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  apply expectedEntireRatio_wrong_denominator_coefficient_eq_zero ν hh hb he
    (Fin.append (fun _ => false) η) c hexp a (Fin.append ε θ)
  simpa only [Fin.append_right] using ha

end PolynomialWigner
