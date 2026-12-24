import PolynomialWigner.WeightedJointPoisson
import PolynomialWigner.ActualSineResolventBoundary

/-! The genuine joint particle Poisson transform has the sine determinant as
its boundary value away from coordinate collisions. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
open CMS

lemma anchoredNevanlinna_signed_boundary (s : AnchoredCountingState)
    (c x : ℝ) :
    (∑b : Bool,signValue b*anchoredNevanlinna s
      ((x:ℂ)+signValue b*(c⁻¹:ℝ)*Complex.I)) =
      (2*Complex.I)*((anchoredNevanlinna s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)).im:ℂ) := by
  have hc : anchoredNevanlinna s ((x:ℂ)-(c⁻¹:ℝ)*Complex.I) =
      star (anchoredNevanlinna s ((x:ℂ)+(c⁻¹:ℝ)*Complex.I)) := by
    rw [Complex.star_def,← anchoredNevanlinna_conj]
    congr 1
    simp [map_add,map_mul,sub_eq_add_neg]
  simp only [Fintype.sum_bool,signValue,Bool.false_eq_true,↓reduceIte,
    one_mul,neg_one_mul]
  rw [show (x:ℂ)+ -(c⁻¹:ℝ)*Complex.I=(x:ℂ)-(c⁻¹:ℝ)*Complex.I by ring,
    ←sub_eq_add_neg,hc,Complex.star_def,Complex.sub_conj]
  push_cast
  ring

theorem weightedJointCountingMeasure_signed_resolvents {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    {c : ℝ} (hc : 0<c) (x : Fin q→ℝ) :
    ((∫t,weightedTensorPoissonKernel c t x ∂weightedJointCountingMeasure ν q : ℝ):ℂ) =
      (∑η : Fin q→Bool,(∏j,signValue (η j))*
        (∫s,∏j,anchoredNevanlinna s (signedBoundaryPoint η c x j) ∂ν)) /
      (2*(Real.pi:ℂ)*Complex.I)^q := by
  classical
  have hi (η : Fin q→Bool) := (expectedEntireRatios_diagonal_mixed_moment ν ha he
    (signedBoundaryPoint η c x) (signedBoundaryPoint_im_ne_zero η hc x)).1
  have hn : (2*(Real.pi:ℂ)*Complex.I)^q≠0 := by
    apply pow_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply (eq_div_iff hn).mpr
  rw [weightedJointCountingMeasure_nevanlinna ν hh ha he hc x,←integral_complex_ofReal]
  simp only [←integral_const_mul]
  rw [←integral_finset_sum _ (fun η _=>(hi η).const_mul _),←integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  dsimp only
  have hp : (∑η : Fin q→Bool,(∏j,signValue (η j))*
      (∏j,anchoredNevanlinna s (signedBoundaryPoint η c x j))) =
      (2*Complex.I)^q*∏j,((anchoredNevanlinna s ((x j:ℂ)+(c⁻¹:ℝ)*Complex.I)).im:ℂ) := by
    rw [show (∑η : Fin q→Bool,(∏j,signValue (η j))*
        (∏j,anchoredNevanlinna s (signedBoundaryPoint η c x j))) =
        ∏j,∑b : Bool,signValue b*anchoredNevanlinna s
          ((x j:ℂ)+signValue b*(c⁻¹:ℝ)*Complex.I) by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro η _
      simp only [Finset.prod_mul_distrib,signedBoundaryPoint]]
    simp_rw [anchoredNevanlinna_signed_boundary]
    simp [Finset.prod_mul_distrib]
  rw [hp]
  push_cast
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (2*(Real.pi:ℂ)*Complex.I)=(2*Complex.I)*(Real.pi:ℂ) by ring,mul_pow]
  field_simp
  ring

theorem tendsto_jointPoisson_sine_density {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) ν)
    (x : Fin q→ℝ) (hx : Function.Injective x) :
    Tendsto (fun n : ℕ=>∫t,weightedTensorPoissonKernel ((n:ℝ)+1) t x
      ∂weightedJointCountingMeasure ν q) atTop
      (nhds (Matrix.det (fun i j=>complexSineKernel (x i) (x j))).re) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_signed_resolvent_product ν hh ha he x hx)
  simpa only [←weightedJointCountingMeasure_signed_resolvents ν hh ha he
    (show 0<((_:ℕ):ℝ)+1 by positivity),Complex.ofReal_re] using h

end PolynomialWigner
