import PolynomialWigner.SineResolventBoundary
import PolynomialWigner.UniversalRatioDeterminant

/-! The actual β=2 hierarchy has the sine determinant as its signed resolvent
boundary density in every order. -/
noncomputable section
open scoped BigOperators Topology
open Filter MeasureTheory
namespace PolynomialWigner
open CMS

theorem integral_resolvent_product {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (η : Fin q→Bool) (v : Fin q→ℂ) (hv : Function.Injective v)
    (hhalf : ∀j,if η j then 0<(v j).im else (v j).im<0) :
    Integrable (fun s=>∏j,anchoredNevanlinna s (v j)) ν ∧
      (∫s,∏j,anchoredNevanlinna s (v j) ∂ν)=cauchyRatioMoment η v := by
  apply integral_resolvent_product_of_cleared_ratio ν ha he η v hv
  · intro j
    have h := hhalf j
    split_ifs at h
    · exact h.ne'
    · exact h.ne
  · exact fun u=>expectedEntireRatio_cleared_determinant ν hh ha he η u v hhalf

theorem tendsto_signed_resolvent_product {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (x : Fin q→ℝ) (hx : Function.Injective x) :
    Tendsto (fun n : ℕ => (∑η : Fin q→Bool,(∏j,signValue (η j))*
      (∫s,∏j,anchoredNevanlinna s (signedBoundaryPoint η ((n:ℝ)+1) x j) ∂ν)) /
        (2*(Real.pi:ℂ)*Complex.I)^q) atTop
      (nhds (Matrix.det (fun i j=>complexSineKernel (x i) (x j)))) := by
  have h (η : Fin q→Bool) (n : ℕ) := (integral_resolvent_product ν hh ha he η
    (signedBoundaryPoint η ((n:ℝ)+1) x) (signedBoundaryPoint_injective η _ x hx)
    (signedBoundaryPoint_halfPlane η (by positivity) x)).2
  simp_rw [h]
  exact tendsto_signed_cauchyRatioMoment x hx

end PolynomialWigner
