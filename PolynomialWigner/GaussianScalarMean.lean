import PolynomialWigner.GaussianEntryIBP
import PolynomialWigner.GaussianLinearJetBounds
import PolynomialWigner.ScalarMeanContraction

/-! Exact Gaussian scalar loop expectations from the actual entry laws. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 1600000

theorem gaussian_singleEntryProduct_ibp (β : Beta) {N : ℕ}
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData 0))
    (v : EntryIndex 1 N × Bool) :
    (∫ω,(entryCoordinate v.2 ((gaussianBulkInput β).entryTuple N ω v.1):ℂ)*
      singleEntryProductDerivative gaussianLinearPencil gaussianLinearPolynomial
        gaussianLinearPencil_realizes ζ hζ l v (0,0) ((gaussianBulkInput β).entryTuple N ω)
      ∂gaussianBulkMeasure β)=
    (gaussianBulkInput β).entryCoordinateVariance N v*
      ∫ω,singleEntryProductDerivative gaussianLinearPencil gaussianLinearPolynomial
        gaussianLinearPencil_realizes ζ hζ l v (if v.2 then (0,1) else (1,0))
          ((gaussianBulkInput β).entryTuple N ω) ∂gaussianBulkMeasure β := by
  obtain ⟨C₀,hC₀,h₀⟩ := gaussianLinearPencil_singleEntryProductDerivative_bounded ζ hζ l v (0,0)
  obtain ⟨C₁,hC₁,h₁⟩ := gaussianLinearPencil_singleEntryProductDerivative_bounded ζ hζ l v
    (if v.2 then (0,1) else (1,0))
  exact gaussian_entry_integrationByParts β v.1 v.2 _ _
    (continuous_singleEntryProductDerivative _ _ _ _ _ _ _ _).measurable
    (continuous_singleEntryProductDerivative _ _ _ _ _ _ _ _).measurable
    (singleEntryProductJet gaussianLinearPencil gaussianLinearPolynomial gaussianLinearPencil_realizes ζ hζ l v)
    (singleEntryProductDerivative_frozen _ _ _ _ _ _ _ _)
    (singleEntryProductDerivative_frozen _ _ _ _ _ _ _ _)
    (C:=C₀+C₁) (add_nonneg hC₀ hC₁)
    (fun z=>⟨(h₀ z).trans (le_add_of_nonneg_right hC₁),
      (h₁ z).trans (le_add_of_nonneg_left hC₀)⟩)

theorem gaussian_singleEntryProduct_integrable (β : Beta) {N : ℕ}
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData 0))
    (v : EntryIndex 1 N × Bool) (q : ℕ×ℕ) :
    Integrable (fun ω=>singleEntryProductDerivative gaussianLinearPencil gaussianLinearPolynomial
      gaussianLinearPencil_realizes ζ hζ l v q ((gaussianBulkInput β).entryTuple N ω))
      (gaussianBulkMeasure β) := by
  obtain ⟨C,hC,hb⟩ := gaussianLinearPencil_singleEntryProductDerivative_bounded ζ hζ l v q
  exact (integrable_const C).mono'
    (((continuous_singleEntryProductDerivative _ _ _ _ _ _ _ _).measurable.comp
      ((gaussianBulkInput β).measurable_entryTuple N)).aestronglyMeasurable)
    (ae_of_all _ (fun ω=>hb ((gaussianBulkInput β).entryTuple N ω)))

theorem gaussian_coordinate_singleEntryProduct_integrable (β : Beta) {N : ℕ}
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData 0))
    (v : EntryIndex 1 N × Bool) (q : ℕ×ℕ) :
    Integrable (fun ω=>(entryCoordinate v.2 ((gaussianBulkInput β).entryTuple N ω v.1):ℂ)*
      singleEntryProductDerivative gaussianLinearPencil gaussianLinearPolynomial
        gaussianLinearPencil_realizes ζ hζ l v q ((gaussianBulkInput β).entryTuple N ω))
      (gaussianBulkMeasure β) := by
  let W := gaussianBulkInput β
  obtain ⟨C,hC,hb⟩ := gaussianLinearPencil_singleEntryProductDerivative_bounded ζ hζ l v q
  have hi : Integrable (fun ω=>‖W.entryTuple N ω v.1‖*C) (gaussianBulkMeasure β) := by
    simpa only [pow_one,WignerInput.entryTuple] using
      (W.moment_integrable N v.1.1 v.1.2.1.1 v.1.2.1.2 1).mul_const C
  apply hi.mono'
  · exact ((((measurable_entryCoordinate v.2).comp ((measurable_pi_apply v.1).comp
      (W.measurable_entryTuple N))).complex_ofReal.mul
      ((continuous_singleEntryProductDerivative _ _ _ _ _ _ _ _).measurable.comp
        (W.measurable_entryTuple N))).aestronglyMeasurable)
  · filter_upwards [] with ω
    rw [norm_mul]
    exact mul_le_mul (norm_entryCoordinate_le v.2 _) (hb _) (norm_nonneg _) (norm_nonneg _)

/-- The entire finite Gaussian loop, including the true covariance channels,
has zero expectation. -/
theorem gaussian_corrected_scalar_loop_mean_zero (β : Beta) {N n : ℕ} (hN : 0<N)
    (ζ σ : ℂ) (hζ : ζ.im≠0) (S : Fin n → SingleResolventTraceData 0)
    (hB : ∀j,(S j).B=distinguished 0) (hscale : ∀j,(S j).scale=σ⁻¹) :
    (∫ω,(gaussianBulkInput β).correctedScalarLoopExpression gaussianLinearPencil ζ σ S
      (fun r=>(gaussianBulkInput β).X N r ω) ∂gaussianBulkMeasure β)=0 := by
  let W := gaussianBulkInput β
  let P := gaussianLinearPencil
  let p := gaussianLinearPolynomial
  let l := List.ofFn S
  let F := fun (v : EntryIndex 1 N × Bool) (q : ℕ×ℕ) (z : EntryIndex 1 N → ℂ)=>singleEntryProductDerivative P p gaussianLinearPencil_realizes ζ hζ l v q z
  have hpoint (ω : GaussianBulkSpace β) :
      W.correctedScalarLoopExpression P ζ σ S (fun r=>W.X N r ω)=
      -(∑v : EntryIndex 1 N × Bool, ((entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*
        F v (0,0) (W.entryTuple N ω)-W.entryCoordinateVariance N v*
        F v (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω))) := by
    rw [W.correctedScalarLoopExpression_eq_coordinate_source P p gaussianLinearPencil_realizes hN
      (by intro _ i j; simp [P,gaussianLinearPencil,Matrix.one_apply])
      (by intro _ r i j; simp [P,gaussianLinearPencil,Matrix.one_apply]) ζ σ S hB hscale ω]
    dsimp only
    rw [W.actual_scalar_dyson_coordinate_identity P p gaussianLinearPencil_realizes N hN ζ hζ ω]
    simp only [F,singleEntryProductDerivative_zero,singleEntryProductDerivative_first,
      W.hermitianMatricesFromEntries_entryTuple,l,neg_mul,Finset.sum_mul,
      Finset.sum_sub_distrib,sub_mul,mul_add,Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    ring
  have hi₀ (v : EntryIndex 1 N × Bool) :=
    gaussian_coordinate_singleEntryProduct_integrable β ζ hζ l v (0,0)
  have hi₁ (v : EntryIndex 1 N × Bool) :=
    (gaussian_singleEntryProduct_integrable β ζ hζ l v (if v.2 then (0,1) else (1,0))).const_mul
      (W.entryCoordinateVariance N v)
  change (∫ω,W.correctedScalarLoopExpression P ζ σ S (fun r=>W.X N r ω) ∂gaussianBulkMeasure β)=0
  simp_rw [hpoint]
  rw [integral_neg]
  have his (v : EntryIndex 1 N × Bool) : Integrable (fun ω=>
      (entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*F v (0,0) (W.entryTuple N ω)-
      W.entryCoordinateVariance N v*F v (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω))
      (gaussianBulkMeasure β) := (hi₀ v).sub (hi₁ v)
  rw [integral_finset_sum Finset.univ (fun v _=>his v)]
  have hz (v : EntryIndex 1 N × Bool) :
      (∫ω,(entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ)*F v (0,0) (W.entryTuple N ω)-
        W.entryCoordinateVariance N v*F v (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω)
        ∂gaussianBulkMeasure β)=0 := by
    rw [integral_sub (hi₀ v) (hi₁ v),integral_const_mul]
    exact sub_eq_zero.mpr (gaussian_singleEntryProduct_ibp β ζ hζ l v)
  simp only [hz,Finset.sum_const_zero,neg_zero]

end PolynomialWigner
