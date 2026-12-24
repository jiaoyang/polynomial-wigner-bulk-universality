import PolynomialWigner.GaussianBulkReference
import PolynomialWigner.EntryConditioning
import PolynomialWigner.ActualCoordinateCovariance

/-! Exact two-real-coordinate laws of the actual Gaussian entry blocks. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner

/-- Standard deviations of the real and imaginary components, including the
genuine GOE diagonal factor and the real GUE diagonal. -/
def gaussianEntryScale (β : Beta) {N : ℕ} (a : EntryIndex 1 N) (b : Bool) : ℝ :=
  match β with
  | .one=>if b then 0 else goeEntryScale a.2.1.1 a.2.1.2
  | .two=>if a.2.1.1=a.2.1.2 then (if b then 0 else (Real.sqrt N)⁻¹)
      else (Real.sqrt N)⁻¹ / Real.sqrt 2

def gaussianEntryPairSample (β : Beta) {N : ℕ} (a : EntryIndex 1 N) (x : ℝ×ℝ) : ℂ :=
  ⟨gaussianEntryScale β a false*x.1,gaussianEntryScale β a true*x.2⟩

theorem gaussianEntryPairSample_continuous (β : Beta) {N : ℕ} (a : EntryIndex 1 N) :
    Continuous (gaussianEntryPairSample β a) := by
  have he : gaussianEntryPairSample β a=fun x : ℝ×ℝ=>
      ((gaussianEntryScale β a false*x.1:ℝ):ℂ)+((gaussianEntryScale β a true*x.2:ℝ):ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [gaussianEntryPairSample]
  rw [he]
  fun_prop

theorem gaussianEntryPairSample_one {N : ℕ} (a : EntryIndex 1 N) (x : ℝ×ℝ) :
    gaussianEntryPairSample .one a x=(goeEntryScale a.2.1.1 a.2.1.2*x.1:ℝ) := by
  apply Complex.ext <;> simp [gaussianEntryPairSample,gaussianEntryScale]

theorem gaussianEntryPairSample_two {N : ℕ} (a : EntryIndex 1 N) (x : ℝ×ℝ) :
    gaussianEntryPairSample .two a x=(Real.sqrt N:ℂ)⁻¹*gueEntrySample a.2.1.1 a.2.1.2 x := by
  have hle := a.2.2
  have hN : 0<N := lt_of_le_of_lt (Nat.zero_le _) a.2.1.1.isLt
  have hsN : Real.sqrt (N:ℝ)≠0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hinv : (Real.sqrt (N:ℝ))⁻¹=Real.sqrt (N:ℝ)/(N:ℝ) := by
    field_simp
  by_cases he : a.2.1.1=a.2.1.2
  · apply Complex.ext <;> simp [gaussianEntryPairSample,gaussianEntryScale,gueEntrySample,he,hinv]
  · have hlt : a.2.1.1<a.2.1.2 := lt_of_le_of_ne hle he
    simp only [gueEntrySample,if_neg he,if_pos hlt,circularGaussian]
    have hs : (Real.sqrt N:ℂ)⁻¹*(((x.1:ℂ)+(x.2:ℂ)*Complex.I)/(Real.sqrt 2:ℂ))=
        ((Real.sqrt N)⁻¹/Real.sqrt 2:ℝ)*((x.1:ℂ)+(x.2:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [hs]
    apply Complex.ext <;> simp [gaussianEntryPairSample,gaussianEntryScale,he,hinv]

theorem gaussianBulkEntry_pair_law (β : Beta) {N : ℕ} (a : EntryIndex 1 N) :
    (gaussianBulkMeasure β).map (fun ω=>(gaussianBulkInput β).entryTuple N ω a)=
      gaussianPairMeasure.map (gaussianEntryPairSample β a) := by
  cases β with
  | one=>
    let f : ℝ→ℂ := fun x=>(goeEntryScale a.2.1.1 a.2.1.2*x:ℝ)
    have hf : Measurable f := by dsimp [f];fun_prop
    have he : (fun ω : GOESpace 1=>(gaussianBulkInput .one).entryTuple N ω a)=
        f ∘ (fun ω=>ω (⟨N,a⟩ : GaussianEntryIndex 1)) := by
      funext ω
      simp [gaussianBulkInput,WignerInput.entryTuple,gaussianOrthogonalInput,goeMatrix,
        gaussianEntryIndex_upper,f,Function.comp_def]
    have hs : gaussianEntryPairSample .one a=f ∘ Prod.fst := by
      funext x
      exact gaussianEntryPairSample_one a x
    rw [he,hs,←Measure.map_map hf (measurable_pi_apply _),←Measure.map_map hf measurable_fst]
    change ((goeMeasure 1).map (fun ω=>ω (⟨N,a⟩ : GaussianEntryIndex 1))).map f=_
    rw [gaussianProduct_map_eval]
    simp [gaussianPairMeasure]
  | two=>
    have hf := (gaussianEntryPairSample_continuous .two a).measurable
    have he : (fun ω : GUESpace 1=>(gaussianBulkInput .two).entryTuple N ω a)=
        gaussianEntryPairSample .two a ∘ (fun ω=>ω (⟨N,a⟩ : GaussianEntryIndex 1)) := by
      funext ω
      simp only [Function.comp_def,gaussianEntryPairSample_two,gaussianBulkInput,
        WignerInput.entryTuple,gaussianUnitaryInput,gueMatrix,gaussianEntryIndex_upper]
    rw [he,←Measure.map_map hf (measurable_pi_apply _)]
    exact congrArg (fun ν : Measure (ℝ×ℝ)=>ν.map (gaussianEntryPairSample .two a))
      (gueMeasure_map_eval (⟨N,a⟩ : GaussianEntryIndex 1))

@[simp] theorem gaussianEntryPairSample_coordinate (β : Beta) {N : ℕ} (a : EntryIndex 1 N)
    (b : Bool) (x : ℝ×ℝ) :
    entryCoordinate b (gaussianEntryPairSample β a x)=gaussianEntryScale β a b*(if b then x.2 else x.1) := by
  cases b <;> rfl

theorem gaussianBulkEntry_integral (β : Beta) {N : ℕ} (a : EntryIndex 1 N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : StronglyMeasurable f) :
    (∫ω,f ((gaussianBulkInput β).entryTuple N ω a) ∂gaussianBulkMeasure β)=
      ∫x,f (gaussianEntryPairSample β a x) ∂gaussianPairMeasure := by
  have hm : Measurable (fun ω=>(gaussianBulkInput β).entryTuple N ω a) :=
    (measurable_pi_apply a).comp ((gaussianBulkInput β).measurable_entryTuple N)
  rw [←integral_map_of_stronglyMeasurable hm hf,gaussianBulkEntry_pair_law]
  exact integral_map_of_stronglyMeasurable (gaussianEntryPairSample_continuous β a).measurable hf

theorem gaussianBulkEntry_coordinate_variance (β : Beta) {N : ℕ} (a : EntryIndex 1 N) (b : Bool) :
    (gaussianBulkInput β).entryCoordinateVariance N (a,b)=(gaussianEntryScale β a b:ℂ)^2 := by
  have hm : Measurable (fun t : ℂ=>(entryCoordinate b t)^2) := by
    cases b <;> simp only [entryCoordinate,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hi := gaussianBulkEntry_integral β a (fun t : ℂ=>(entryCoordinate b t)^2) hm.stronglyMeasurable
  simp only [gaussianEntryPairSample_coordinate,mul_pow] at hi
  rw [integral_const_mul] at hi
  cases b
  · simp only [WignerInput.entryCoordinateVariance,Prod.fst,Prod.snd,Bool.false_eq_true,↓reduceIte]
    rw [WignerInput.entryCumulantCoefficient_one_zero]
    simp only [entryCoordinate,Bool.false_eq_true,↓reduceIte,pow_two] at hi ⊢
    rw [hi]
    simp only [←pow_two,gaussianPair_integral_fst_sq,mul_one,Complex.ofReal_pow]
  · simp only [WignerInput.entryCoordinateVariance,Prod.fst,Prod.snd,↓reduceIte]
    rw [WignerInput.entryCumulantCoefficient_zero_one]
    simp only [entryCoordinate,↓reduceIte,pow_two] at hi ⊢
    rw [hi]
    simp only [←pow_two,gaussianPair_integral_snd_sq,mul_one,Complex.ofReal_pow]

end PolynomialWigner
