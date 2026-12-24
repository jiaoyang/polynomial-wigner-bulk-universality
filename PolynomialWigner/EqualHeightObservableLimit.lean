import PolynomialWigner.LoopEquations

/-! The genuine matched characteristic observable on equal-height sign rays
has its deterministic limit. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner

def signedHeightPoint (upper : Bool) (x R : ℝ) : ℂ :=
  (x:ℂ)+Complex.I*CMS.signValue upper*(R:ℂ)

@[simp] theorem reflect_signedHeightPoint_im (upper : Bool) (x R : ℝ) :
    (reflectComplex upper (signedHeightPoint upper x R)).im=R := by
  cases upper <;> simp [reflectComplex,signedHeightPoint,CMS.signValue]

theorem signedHeightPoint_sub (upper : Bool) (x y R : ℝ) :
    signedHeightPoint upper x R-signedHeightPoint upper y R=((x-y:ℝ):ℂ) := by
  simp only [signedHeightPoint,Complex.ofReal_sub]
  ring

theorem signedRatioPhase_equal_height (upper : Bool) (x y R : ℝ) :
    signedRatioPhase upper (signedHeightPoint upper x R) (signedHeightPoint upper y R)=
      CMS.signValue upper*((x-y:ℝ):ℂ)*Complex.I := by
  cases upper <;> simp only [signedRatioPhase,if_true,Bool.false_eq_true,if_false,
    signedHeightPoint_sub,CMS.signValue_true,CMS.signValue_false,one_mul,neg_one_mul,neg_mul]

theorem tendsto_expectedEntireCharacteristicRatios_equalHeight_matched {q : ℕ}
    (ν : Measure AnchoredCountingState) [IsProbabilityMeasure ν]
    (hh : ExactAnchoredHierarchy ν .two) {a : ℝ} (ha : 0<a)
    (he : Integrable (fun s : AnchoredCountingState => Real.exp (a*‖s.val.2‖^2)) ν)
    (τ : Fin q → Bool) (ξ ζ : Fin q → ℝ) :
    Tendsto (fun R : ℝ => expectedEntireCharacteristicRatios ν
      (fun j => signedHeightPoint (τ j) (ξ j) R)
      (fun j => signedHeightPoint (τ j) (ζ j) R)) atTop
      (𝓝 (Complex.exp (-(∑j, CMS.signValue (τ j)*((ξ j-ζ j:ℝ):ℂ)*Complex.I)))) := by
  let C : ℝ := 1+∑j, |ξ j-ζ j|
  have hC : 0<C := by
    have := Finset.sum_nonneg (fun j (_ : j∈Finset.univ) => abs_nonneg (ξ j-ζ j))
    dsimp [C]
    linarith
  have hCb j : |ξ j-ζ j|≤C := by
    have h := Finset.single_le_sum (f := fun j : Fin q => |ξ j-ζ j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    dsimp [C]
    linarith
  have hd : Tendsto (fun R : ℝ => C/R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using tendsto_inv_atTop_zero.const_mul C
  have hgeom : ∀ᶠ R : ℝ in atTop, 0<R ∧ 0<C/R ∧
      (∀j, R≤(reflectComplex (τ j) (signedHeightPoint (τ j) (ξ j) R)).im) ∧
      (∀j, R≤(reflectComplex (τ j) (signedHeightPoint (τ j) (ζ j) R)).im) ∧
      ∀j, ‖signedHeightPoint (τ j) (ξ j) R-signedHeightPoint (τ j) (ζ j) R‖≤(C/R)*R := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    refine ⟨hR,div_pos hC hR,?_,?_,?_⟩
    · intro j
      simp
    · intro j
      simp
    · intro j
      rw [signedHeightPoint_sub,Complex.norm_real,Real.norm_eq_abs,div_mul_cancel₀ _ hR.ne']
      exact hCb j
  have ht := tendsto_expectedEntireCharacteristicRatios_signed_normalized ν hh ha he τ
    (fun R j => signedHeightPoint (τ j) (ξ j) R)
    (fun R j => signedHeightPoint (τ j) (ζ j) R) (fun R => R) (fun R => C/R) hd hgeom
  simp only [signedRatioPhase_equal_height] at ht
  have hh := ht.const_mul (Complex.exp (-(∑j, CMS.signValue (τ j)*((ξ j-ζ j:ℝ):ℂ)*Complex.I)))
  simpa only [← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul,mul_one] using hh

end PolynomialWigner
