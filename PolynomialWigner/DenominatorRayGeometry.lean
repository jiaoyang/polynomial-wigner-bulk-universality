import PolynomialWigner.LoopEquations
import PolynomialWigner.RatioGrowthGeometry
import PolynomialWigner.CMS.CoordinatePolynomial

/-! Moving one denominator vertically preserves real ordering and gives an
actual exponentially decaying expectation bound with a logarithmic error. -/
noncomputable section
open scoped Topology BigOperators
open MeasureTheory Filter Asymptotics
namespace PolynomialWigner
open CMS

def denominatorRay {q : ℕ} (z : Point (q+q)) (a : Fin q) (η : Sign) (R : ℝ) : Point (q+q) :=
  Function.update z (Fin.natAdd q a) ((z (Fin.natAdd q a)).re+Complex.I*signValue η*(R:ℂ))

@[simp] theorem denominatorRay_numerator {q : ℕ} (z : Point (q+q)) (a j : Fin q) (η : Sign) (R : ℝ) :
    denominatorRay z a η R (Fin.castAdd q j)=z (Fin.castAdd q j) := by
  apply Function.update_of_ne
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.coe_castAdd,Fin.coe_natAdd] at hv
  omega

@[simp] theorem denominatorRay_denominator_self {q : ℕ} (z : Point (q+q)) (a : Fin q) (η : Sign) (R : ℝ) :
    denominatorRay z a η R (Fin.natAdd q a)=(z (Fin.natAdd q a)).re+Complex.I*signValue η*(R:ℂ) := by
  simp [denominatorRay]

theorem denominatorRay_denominator_ne {q : ℕ} (z : Point (q+q)) (a j : Fin q) (η : Sign) (R : ℝ)
    (hj : j≠a) : denominatorRay z a η R (Fin.natAdd q j)=z (Fin.natAdd q j) := by
  apply Function.update_of_ne
  simpa using hj

@[simp] theorem denominatorRay_re {q : ℕ} (z : Point (q+q)) (a : Fin q) (η : Sign) (R : ℝ) (j : Fin (q+q)) :
    (denominatorRay z a η R j).re=(z j).re := by
  by_cases hj : j=Fin.natAdd q a
  · subst j
    cases η <;> simp [denominatorRay,signValue]
  · simp [denominatorRay,Function.update_of_ne hj]

@[simp] theorem denominatorRay_abs_im_self {q : ℕ} (z : Point (q+q)) (a : Fin q) (η : Sign)
    {R : ℝ} (hR : 0≤R) : |(denominatorRay z a η R (Fin.natAdd q a)).im|=R := by
  cases η <;> simp [denominatorRay,signValue,abs_of_nonneg hR]

theorem denominatorRay_eq_affine {q : ℕ} (z : Point (q+q)) (a : Fin q) (η : Sign) (R : ℝ) :
    denominatorRay z a η R=affinePoint
      (Function.update z (Fin.natAdd q a) ((z (Fin.natAdd q a)).re:ℂ))
      (verticalCoordinateDirection (Fin.natAdd q a) η) (R:ℂ) := by
  funext j
  by_cases hj : j=Fin.natAdd q a
  · subst j
    simp [denominatorRay,affinePoint,verticalCoordinateDirection]
  · simp only [denominatorRay,affinePoint,verticalCoordinateDirection,Function.update_of_ne hj,Pi.single_eq_of_ne hj,zero_mul,add_zero]

theorem denominatorRay_mem_chamber {q : ℕ} {z : Point (q+q)} {σ : Fin (q+q) → Sign}
    (hz : z ∈ OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ)
    (a : Fin q) {R : ℝ} (hR : 0<R) :
    denominatorRay z a (σ (Fin.natAdd q a)) R ∈
      OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ := by
  constructor
  · intro i j hij
    simpa only [denominatorRay_re] using hz.1 i j hij
  · intro j hj
    by_cases hja : j=Fin.natAdd q a
    · subst j
      cases hs : σ (Fin.natAdd q a) <;> simp [denominatorRay,hs,signValue,hR]
    · simpa [denominatorRay,Function.update_of_ne hja] using hz.2 j hj

theorem denominatorRay_restore {q : ℕ} {z : Point (q+q)} {σ : Fin (q+q) → Sign}
    (hz : z ∈ OrderedMixedDomain (q+q) (ratioDenominatorIndices q) σ) (a : Fin q) :
    denominatorRay z a (σ (Fin.natAdd q a)) |(z (Fin.natAdd q a)).im|=z := by
  have hs := hz.2 _ (mem_ratioDenominatorIndices q a)
  have hv : ((z (Fin.natAdd q a)).re:ℂ)+Complex.I*signValue (σ (Fin.natAdd q a))*
      ((|(z (Fin.natAdd q a)).im|:ℝ):ℂ)=z (Fin.natAdd q a) := by
    cases hσ : σ (Fin.natAdd q a) <;> simp only [hσ,Bool.false_eq_true,↓reduceIte] at hs
    · apply Complex.ext <;> simp only [hσ,signValue,Bool.false_eq_true,↓reduceIte,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.I_re,Complex.neg_re,Complex.one_re,Complex.add_im,
        Complex.mul_im,Complex.ofReal_im,Complex.I_im,Complex.neg_im,Complex.one_im,
        zero_mul,mul_zero,sub_zero,zero_sub,zero_add,add_zero,mul_one,one_mul,
        neg_mul,abs_of_neg hs,neg_neg]
    · apply Complex.ext <;> simp only [hσ,signValue,Bool.false_eq_true,↓reduceIte,Complex.add_re,Complex.mul_re,
        Complex.ofReal_re,Complex.I_re,Complex.one_re,Complex.add_im,
        Complex.mul_im,Complex.ofReal_im,Complex.I_im,Complex.one_im,
        zero_mul,mul_zero,sub_zero,zero_add,add_zero,mul_one,one_mul,abs_of_pos hs]
  simp only [denominatorRay,hv,Function.update_eq_self]

/-- The single denominator ray has a genuine negative linear exponential
rate. All remaining growth is a proved sublinear logarithmic quadratic. -/
theorem expectedEntireRatio_denominatorRay_growth {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {b : ℝ} (hb : 0<b)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (b*‖s.val.2‖^2)) ν)
    (z : Point (q+q)) (a : Fin q) (η : Sign) (hz : ∀j, 1≤|(z j).im|) :
    ∃ (K : ℝ) (g : ℝ → ℝ), g =o[atTop] (fun R => R) ∧
      ∀ᶠ R in atTop, ‖expectedEntireRatioFunction ν (denominatorRay z a η R)‖≤
        K*Real.exp (-R+g R) := by
  let A : ℝ := ∑j : Fin q, |(z (Fin.castAdd q j)).im|
  let M : ℝ := ∑j : Fin q, |(z (Fin.castAdd q j)).re-(z (Fin.natAdd q j)).re|
  let C : ℝ := 1+∑j : Fin (q+q), |(z j).im|
  let g : ℝ → ℝ := fun R => (3*(q:ℝ)*(2*Real.log R+M))^2/(4*bulkExponentialScale)
  have hq : 0<q := a.pos
  have hM : 0≤M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hg : g =o[atTop] (fun R => R) := by
    convert isLittleO_quadratic_log 2 M ((3*(q:ℝ))^2/(4*bulkExponentialScale)) using 1
    funext R
    dsimp [g]
    ring
  refine ⟨6*(q:ℝ)*Real.exp A,g,hg,?_⟩
  filter_upwards [eventually_ge_atTop C] with R hR
  have hC : 1≤C := le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hR1 : 1≤R := hC.trans hR
  have hR0 : 0≤R := zero_le_one.trans hR1
  have hbound j : |(z j).im|≤R := by
    have hj : |(z j).im|≤∑k : Fin (q+q), |(z k).im| :=
      Finset.single_le_sum (f := fun k : Fin (q+q) => |(z k).im|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    dsimp [C] at hR
    linarith
  let u : Fin q → ℂ := fun j => denominatorRay z a η R (Fin.castAdd q j)
  let v : Fin q → ℂ := fun j => denominatorRay z a η R (Fin.natAdd q j)
  have hu j : 1≤|(u j).im| := by simpa [u] using hz (Fin.castAdd q j)
  have huH j : |(u j).im|≤R := by simpa [u] using hbound (Fin.castAdd q j)
  have hv j : 1≤|(v j).im| := by
    by_cases hj : j=a
    · subst j
      simpa only [v,denominatorRay_abs_im_self z a η hR0] using hR1
    · simpa only [v,denominatorRay_denominator_ne z a j η R hj] using hz (Fin.natAdd q j)
  have hvH j : |(v j).im|≤R := by
    by_cases hj : j=a
    · subst j
      simp only [v,denominatorRay_abs_im_self z a η hR0,le_refl]
    · simpa only [v,denominatorRay_denominator_ne z a j η R hj] using hbound (Fin.natAdd q j)
  have hr j : |(u j).re-(v j).re|≤M := by
    simpa only [u,v,denominatorRay_re,M] using
      (Finset.single_le_sum (f := fun j : Fin q => |(z (Fin.castAdd q j)).re-(z (Fin.natAdd q j)).re|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hs : (∑j, (|(u j).im|-|(v j).im|))≤A-R := by
    have hvsum : R≤∑j, |(v j).im| := by
      have ht := Finset.single_le_sum (f := fun j : Fin q => |(v j).im|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      simpa only [v,denominatorRay_abs_im_self z a η hR0] using ht
    rw [Finset.sum_sub_distrib]
    have hus : (∑j, |(u j).im|)=A := by simp [u,A]
    rw [hus]
    linarith
  have h := expectedEntireCharacteristicRatios_height_range_bound hq ν hh hb he u v hR1 hM hu huH hv hvH hr
  change ‖expectedEntireCharacteristicRatios ν u v‖≤_
  calc
    _ ≤ 6*(q:ℝ)*Real.exp ((∑j, (|(u j).im|-|(v j).im|))+g R) := h
    _ ≤ 6*(q:ℝ)*Real.exp (A-R+g R) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add_right hs _)) (by positivity)
    _ = _ := by rw [show A-R+g R=A+(-R+g R) by ring,Real.exp_add]; ring

end PolynomialWigner
