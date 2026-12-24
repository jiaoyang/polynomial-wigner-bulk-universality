import PolynomialWigner.AnchoredCubicRecovery

/-! Uniform anchor moment envelopes for the genuine cubic and derivative-pair
collision integrals. These justify dominated convergence under the actual
counting-state law. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ComplexConjugate CompactlySupported
namespace PolynomialWigner
set_option maxHeartbeats 1000000

 theorem exists_real_shift_cubic_uniform_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀c A y:ℝ,0≤A →
      (μ Set.univ).toReal≤A → |c|≤A → 0<y → y≤1 →
      ‖y^2*∫x,f x*‖(c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
        ((c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im‖≤C*A^3 := by
  obtain ⟨C0,hC0,h0⟩ := exists_weightedCauchyCubic_measure_bound f
  obtain ⟨B,C,hB,hC,h⟩ := real_shift_cubic_integral_bound f
  refine ⟨C0+2*B*C+C,by positivity,?_⟩
  intro μ hμ c A y hA hm hc hy hy1
  letI := hμ
  rw [real_shift_cubic_integral_eq μ f c hy hy1]
  have hc2 : c^2≤A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hb0 : C0*(μ Set.univ).toReal^3≤C0*A^3 := by gcongr
  have hb1 : y*(2*|c| *B*C*(μ Set.univ).toReal^2)≤1*(2*A*B*C*A^2) := by gcongr
  have hb2 : y^2*(c^2*C*(μ Set.univ).toReal)≤1^2*(A^2*C*A) := by gcongr
  calc
    _≤‖y^2*∫x,f x*‖weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
        (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im‖+
      ‖y^2*∫x,f x*((((c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I))*
        conj ((c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I))).re*
        ((c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im-
        (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)*
          conj (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I))).re*
          (weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I)).im)‖ := norm_add_le _ _
    _≤C0*(μ Set.univ).toReal^3+
        (y*(2*|c| *B*C*(μ Set.univ).toReal^2)+y^2*(c^2*C*(μ Set.univ).toReal)) :=
      add_le_add (h0 μ y hy hy1) (h μ hμ c y hy hy1).2
    _≤C0*A^3+(1*(2*A*B*C*A^2)+1^2*(A^2*C*A)) := add_le_add hb0 (add_le_add hb1 hb2)
    _=_ := by ring

 theorem exists_real_shift_pair_uniform_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀μ : Measure ℝ,IsFiniteMeasure μ → ∀c A y:ℝ,0≤A →
      (μ Set.univ).toReal≤A → |c|≤A → 0<y → y≤1 →
      ‖y^2*∫x,f x*(weightedCauchyTransformDerivative μ ((x:ℂ)+(y:ℂ)*Complex.I)*
        conj ((c:ℂ)+weightedCauchyTransform μ ((x:ℂ)+(y:ℂ)*Complex.I))).im‖≤C*A^2 := by
  obtain ⟨C0,hC0,h0⟩ := exists_weightedCauchyDerivativePair_measure_bound f
  obtain ⟨C,hC,h⟩ := real_shift_pair_integral_bound f
  refine ⟨C0+C,by positivity,?_⟩
  intro μ hμ c A y hA hm hc hy hy1
  letI := hμ
  rw [real_shift_pair_integral_eq μ f c hy hy1]
  have hb0 : C0*(μ Set.univ).toReal^2≤C0*A^2 := by gcongr
  have hb1 : y*(|c| *C*(μ Set.univ).toReal)≤1*(A*C*A) := by gcongr
  apply (norm_add_le _ _).trans
  apply (add_le_add (h0 μ y hy hy1) (h μ hμ c y hy hy1).2).trans
  calc
    _≤C0*A^2+1*(A*C*A) := add_le_add hb0 hb1
    _=_ := by ring

 theorem exists_integrated_anchored_cubic_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s : AnchoredCountingState,anchoredLinearCoefficient s=0 →
      ∀y:ℝ,0<y → y≤1 →
      ‖y^2*∫x,f x*‖anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)‖^2*
        (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I)).im‖≤C*‖s.val.2‖^3 := by
  obtain ⟨C,hC,h⟩ := exists_real_shift_cubic_uniform_bound f
  refine ⟨C,hC,?_⟩
  intro s hs y hy hy1
  have hm : (weightedCountingStateMeasure s Set.univ).toReal≤‖s.val.2‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedCountingStateMeasure_univ_le s)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have he (x:ℝ) := anchoredNevanlinna_eq_real_add_weightedCauchy s hs
    (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne')
  simp_rw [he]
  exact h (weightedCountingStateMeasure s) inferInstance s.val.2.re ‖s.val.2‖ y
    (norm_nonneg _) hm (Complex.abs_re_le_norm _) hy hy1

 theorem exists_integrated_anchored_pair_anchor_bound (f : ℝ →C_c ℝ) :
    ∃C:ℝ,0≤C ∧ ∀s : AnchoredCountingState,anchoredLinearCoefficient s=0 →
      ∀y:ℝ,0<y → y≤1 →
      ‖y^2*∫x,f x*(anchoredDerivative s ((x:ℂ)+(y:ℂ)*Complex.I)*
        conj (anchoredNevanlinna s ((x:ℂ)+(y:ℂ)*Complex.I))).im‖≤C*‖s.val.2‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_real_shift_pair_uniform_bound f
  refine ⟨C,hC,?_⟩
  intro s hs y hy hy1
  have hm : (weightedCountingStateMeasure s Set.univ).toReal≤‖s.val.2‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightedCountingStateMeasure_univ_le s)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have he (x:ℝ) := anchoredNevanlinna_eq_real_add_weightedCauchy s hs
    (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne')
  have hd (x:ℝ) := anchoredDerivative_eq_weightedCauchy_of_zero s hs
    (z:=(x:ℂ)+(y:ℂ)*Complex.I) (by simpa using hy.ne')
  simp_rw [he,hd]
  exact h (weightedCountingStateMeasure s) inferInstance s.val.2.re ‖s.val.2‖ y
    (norm_nonneg _) hm (Complex.abs_re_le_norm _) hy hy1

end PolynomialWigner
