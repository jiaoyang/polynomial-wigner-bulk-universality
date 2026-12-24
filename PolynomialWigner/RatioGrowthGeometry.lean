import PolynomialWigner.LoopEquations

/-! Geometric specializations of the proved characteristic-ratio bound for
CMS coefficient comparisons. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

theorem ratioHeightCost_le_of_height_range {u v : ℂ} {H M : ℝ} (hH : 1≤H)
    (hu : 1≤u.im) (huH : u.im≤H) (hv : 1≤v.im) (hvH : v.im≤H)
    (hr : |u.re-v.re|≤M) : ratioHeightCost u v H≤2*Real.log H+M := by
  have hp : 0<H := zero_lt_one.trans_le hH
  have hup : 0<u.im := zero_lt_one.trans_le hu
  have hvp : 0<v.im := zero_lt_one.trans_le hv
  have hlu := Real.log_le_log hup huH
  have hlv := Real.log_le_log hvp hvH
  have hnu := Real.log_nonneg hu
  have hnv := Real.log_nonneg hv
  have hdiv := (div_le_self (abs_nonneg (u.re-v.re)) hH).trans hr
  rw [ratioHeightCost,Real.log_div hup.ne' hp.ne',Real.log_div hp.ne' hvp.ne',
    abs_of_nonpos (sub_nonpos.mpr hlu),abs_of_nonneg (sub_nonneg.mpr hlv)]
  linarith

theorem ratioHeightCost_eq_of_equal_height {u v : ℂ} {H : ℝ} (hH : 0<H)
    (hu : u.im=H) (hv : v.im=H) : ratioHeightCost u v H=|u.re-v.re|/H := by
  simp [ratioHeightCost,hu,hv,div_self hH.ne']

/-- Equal-height sign rays give a uniform bound for the actual expectation. -/
theorem expectedEntireCharacteristicRatios_equal_height_bound {q : ℕ} (hq : 0<q)
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (u v : Fin q → ℂ) {H M : ℝ} (hH : 1≤H) (hM : 0≤M)
    (hu : ∀j, |(u j).im|=H) (hv : ∀j, |(v j).im|=H)
    (hr : ∀j, |(u j).re-(v j).re|≤M) :
    ‖expectedEntireCharacteristicRatios ν u v‖≤
      6*(q:ℝ)*Real.exp ((3*(q:ℝ)*M)^2/(4*bulkExponentialScale)) := by
  have hp : 0<H := zero_lt_one.trans_le hH
  have hnu j : (u j).im≠0 := abs_pos.mp (by rw [hu j]; exact hp)
  have hnv j : (v j).im≠0 := abs_pos.mp (by rw [hv j]; exact hp)
  have hc j : ratioHeightCost (upperRepresentative (u j)) (upperRepresentative (v j)) H≤M := by
    rw [ratioHeightCost_eq_of_equal_height hp (by simpa using hu j) (by simpa using hv j),
      upperRepresentative_re,upperRepresentative_re]
    exact (div_le_self (abs_nonneg _) hH).trans (hr j)
  have h := expectedEntireCharacteristicRatios_growth hq ν hh ha he u v hnu hnv
    (fun _ => H) (fun _ => hp) hM hc
  simpa only [hu,hv,sub_self,Finset.sum_const_zero,zero_add] using h

/-- Heights between one and H cost at most O(log H), uniformly over the
choice of upper and lower endpoint half-planes. -/
theorem expectedEntireCharacteristicRatios_height_range_bound {q : ℕ} (hq : 0<q)
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (u v : Fin q → ℂ) {H M : ℝ} (hH : 1≤H) (hM : 0≤M)
    (hu : ∀j, 1≤|(u j).im|) (huH : ∀j, |(u j).im|≤H)
    (hv : ∀j, 1≤|(v j).im|) (hvH : ∀j, |(v j).im|≤H)
    (hr : ∀j, |(u j).re-(v j).re|≤M) :
    ‖expectedEntireCharacteristicRatios ν u v‖≤6*(q:ℝ)*
      Real.exp ((∑j, (|(u j).im|-|(v j).im|))+
        (3*(q:ℝ)*(2*Real.log H+M))^2/(4*bulkExponentialScale)) := by
  have hp : 0<H := zero_lt_one.trans_le hH
  have hnu j : (u j).im≠0 := abs_pos.mp (zero_lt_one.trans_le (hu j))
  have hnv j : (v j).im≠0 := abs_pos.mp (zero_lt_one.trans_le (hv j))
  apply expectedEntireCharacteristicRatios_growth hq ν hh ha he u v hnu hnv
    (fun _ => H) (fun _ => hp) (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hH)) hM)
  intro j
  apply ratioHeightCost_le_of_height_range hH
  · simpa using hu j
  · simpa using huH j
  · simpa using hv j
  · simpa using hvH j
  · simpa using hr j

end PolynomialWigner
