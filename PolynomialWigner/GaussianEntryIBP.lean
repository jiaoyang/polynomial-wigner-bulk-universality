import PolynomialWigner.GaussianEntryLaw
import PolynomialWigner.GaussianJetIBP

/-! Exact entry conditioning and Gaussian integration by parts, with genuine
mixed derivatives and no Taylor remainder. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner

theorem continuous_complex_pair : Continuous (fun p : ℝ×ℝ=>(⟨p.1,p.2⟩:ℂ)) := by
  have he : (fun p : ℝ×ℝ=>(⟨p.1,p.2⟩:ℂ))=fun p=>(p.1:ℂ)+(p.2:ℂ)*Complex.I := by
    funext p
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

/-- The coefficient in exact Gaussian IBP is the actual Wigner coordinate
variance, rather than a separately assigned normalization. -/
theorem gaussianBulkEntry_jet_ibp (β : Beta) {N : ℕ} (a : EntryIndex 1 N) (b : Bool)
    (J : BivariateSmoothJet)
    (hF : Measurable (fun x : ℂ=>J.value (0,0) x.re x.im))
    (hD : Measurable (fun x : ℂ=>J.value (if b then (0,1) else (1,0)) x.re x.im))
    {C : ℝ} (hC : 0≤C)
    (hb : ∀x y,‖J.value (0,0) x y‖≤C ∧
      ‖J.value (if b then (0,1) else (1,0)) x y‖≤C) :
    (∫x : ℂ,(entryCoordinate b x:ℂ)*J.value (0,0) x.re x.im
      ∂(gaussianBulkMeasure β).map (fun ω=>(gaussianBulkInput β).entryTuple N ω a))=
      (gaussianBulkInput β).entryCoordinateVariance N (a,b)*
      ∫x : ℂ,J.value (if b then (0,1) else (1,0)) x.re x.im
      ∂(gaussianBulkMeasure β).map (fun ω=>(gaussianBulkInput β).entryTuple N ω a) := by
  have hm := (gaussianEntryPairSample_continuous β a).measurable
  have hFi := ((measurable_entryCoordinate b).complex_ofReal.mul hF).stronglyMeasurable
  rw [gaussianBulkEntry_pair_law,integral_map_of_stronglyMeasurable hm hFi,
    integral_map_of_stronglyMeasurable hm hD.stronglyMeasurable,gaussianBulkEntry_coordinate_variance]
  have hFpair : Measurable (fun p : ℝ×ℝ=>J.value (0,0) p.1 p.2) :=
    hF.comp continuous_complex_pair.measurable
  have hDpair : Measurable (fun p : ℝ×ℝ=>J.value (if b then (0,1) else (1,0)) p.1 p.2) :=
    hD.comp continuous_complex_pair.measurable
  cases b
  · simpa only [entryCoordinate,gaussianEntryPairSample_coordinate,gaussianEntryPairSample,Bool.false_eq_true,↓reduceIte,
      Complex.ofReal_mul] using J.gaussian_pair_scaled_real (gaussianEntryScale β a false)
        (gaussianEntryScale β a true) hFpair hDpair hC hb
  · simpa only [entryCoordinate,gaussianEntryPairSample_coordinate,gaussianEntryPairSample,↓reduceIte,
      Complex.ofReal_mul] using J.gaussian_pair_scaled_imag (gaussianEntryScale β a false)
        (gaussianEntryScale β a true) hFpair hDpair hC hb

/-- Global finite-entry Gaussian IBP. The only derivative premise is the
actual first derivative of the supplied smooth jet. -/
theorem gaussian_entry_integrationByParts (β : Beta) {N : ℕ} (a : EntryIndex 1 N) (b : Bool)
    (F D : (EntryIndex 1 N → ℂ) → ℂ) (hF : Measurable F) (hD : Measurable D)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (hJ₀ : ∀y x,(J y).value (0,0) x.re x.im=F (replaceEntry a x y))
    (hJ₁ : ∀y x,(J y).value (if b then (0,1) else (1,0)) x.re x.im=D (replaceEntry a x y))
    {C : ℝ} (hC : 0≤C) (hb : ∀z,‖F z‖≤C ∧ ‖D z‖≤C) :
    (∫ω,(entryCoordinate b ((gaussianBulkInput β).entryTuple N ω a):ℂ)*
      F ((gaussianBulkInput β).entryTuple N ω) ∂gaussianBulkMeasure β)=
      (gaussianBulkInput β).entryCoordinateVariance N (a,b)*
      ∫ω,D ((gaussianBulkInput β).entryTuple N ω) ∂gaussianBulkMeasure β := by
  let W := gaussianBulkInput β
  let μ := gaussianBulkMeasure β
  let X : EntryIndex 1 N → GaussianBulkSpace β → ℂ := fun j ω=>W.entryTuple N ω j
  have hX (j) : Measurable (X j) := (measurable_pi_apply j).comp (W.measurable_entryTuple N)
  have hind : iIndepFun X μ := W.independent_entries N
  let AF : (EntryIndex 1 N → ℂ) → ℂ := fun z=>(entryCoordinate b (z a):ℂ)*F z
  have hAF : Measurable AF :=
    (((measurable_entryCoordinate b).comp (measurable_pi_apply a)).complex_ofReal).mul hF
  have hiF : Integrable (fun ω=>AF (W.entryTuple N ω)) μ := by
    have hi : Integrable (fun ω=>‖W.entryTuple N ω a‖*C) μ := by
      simpa only [pow_one,WignerInput.entryTuple] using
        (W.moment_integrable N a.1 a.2.1.1 a.2.1.2 1).mul_const C
    apply hi.mono' (hAF.comp (W.measurable_entryTuple N)).aestronglyMeasurable
    filter_upwards [] with ω
    dsimp only [AF,Function.comp_def]
    rw [norm_mul]
    exact mul_le_mul (norm_entryCoordinate_le b _) (hb _).1 (norm_nonneg _) (norm_nonneg _)
  have hiD : Integrable (fun ω=>D (W.entryTuple N ω)) μ :=
    (integrable_const C).mono' (hD.comp (W.measurable_entryTuple N)).aestronglyMeasurable
      (ae_of_all _ (fun ω=>(hb _).2))
  have hfreezeF := integral_freeze_entry X a hX hind AF hAF hiF
  have hfreezeD := integral_freeze_entry X a hX hind D hD hiD
  change (∫ω,AF (W.entryTuple N ω) ∂μ)=_
  rw [hfreezeF,hfreezeD,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have hreplace : Measurable (fun x : ℂ=>replaceEntry a x y) :=
    (measurable_replaceEntry a).comp (measurable_id.prodMk measurable_const)
  have hJm₀ : Measurable (fun x : ℂ=>(J y).value (0,0) x.re x.im) := by
    simpa only [hJ₀] using hF.comp hreplace
  have hJm₁ : Measurable (fun x : ℂ=>(J y).value (if b then (0,1) else (1,0)) x.re x.im) := by
    simpa only [hJ₁] using hD.comp hreplace
  have hJbound (s t : ℝ) : ‖(J y).value (0,0) s t‖≤C ∧
      ‖(J y).value (if b then (0,1) else (1,0)) s t‖≤C := by
    simpa only [←hJ₀ y (⟨s,t⟩:ℂ),←hJ₁ y (⟨s,t⟩:ℂ)] using hb (replaceEntry a (⟨s,t⟩:ℂ) y)
  have hh := gaussianBulkEntry_jet_ibp β a b (J y) hJm₀ hJm₁ hC hJbound
  simpa only [hJ₀,hJ₁,AF,replaceEntry_same] using hh

end PolynomialWigner
