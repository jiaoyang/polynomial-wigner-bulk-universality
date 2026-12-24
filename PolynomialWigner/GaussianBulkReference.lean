import PolynomialWigner.GaussianOrthogonalInput
import PolynomialWigner.GaussianUnitaryInput
import PolynomialWigner.CanonicalSpectralRealization
import PolynomialWigner.CanonicalScaledProcess
import PolynomialWigner.AnchoredFullConvergence
import PolynomialWigner.HierarchyIntensity

/-! Actual Gaussian bulk reference laws. Their finite approximants are the
measurably enumerated eigenvalues of the constructed GOE/GUE matrices. -/
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter
namespace PolynomialWigner

/-- The linear polynomial selecting the sole Gaussian matrix. -/
def gaussianLinearPolynomial : NCPolynomial 1 := FreeAlgebra.ι ℂ 0

theorem gaussianLinearPolynomial_selfAdjoint : SelfAdjointPolynomial gaussianLinearPolynomial := by
  intro N X hX
  simpa only [gaussianLinearPolynomial,evalMatrix,FreeAlgebra.lift_ι_apply] using hX 0

abbrev GaussianBulkSpace : Beta → Type
  | .one=>GOESpace 1
  | .two=>GUESpace 1

instance gaussianBulkSpace_measurable (β : Beta) : MeasurableSpace (GaussianBulkSpace β) := by
  cases β <;> infer_instance

def gaussianBulkMeasure (β : Beta) : Measure (GaussianBulkSpace β) :=
  match β with
  | .one=>goeMeasure 1
  | .two=>gueMeasure 1

instance gaussianBulkMeasure_probability (β : Beta) : IsProbabilityMeasure (gaussianBulkMeasure β) := by
  cases β with
  | one=>change IsProbabilityMeasure (goeMeasure 1);infer_instance
  | two=>change IsProbabilityMeasure (gueMeasure 1);infer_instance

/-- Both values of β refer to genuine independently sampled Gaussian matrices. -/
def gaussianBulkInput (β : Beta) : WignerInput 1 β (GaussianBulkSpace β) (gaussianBulkMeasure β) :=
  match β with
  | .one=>gaussianOrthogonalInput 1
  | .two=>gaussianUnitaryInput 1

def gaussianBulkSpectrum (β : Beta) : SpectralRealization (gaussianBulkInput β) gaussianLinearPolynomial :=
  canonicalSpectralRealization (gaussianBulkInput β) gaussianLinearPolynomial gaussianLinearPolynomial_selfAdjoint

def gaussianBulkProcess (β : Beta) : ScaledProcess (gaussianBulkSpectrum β) 0 1 :=
  canonicalScaledProcess (gaussianBulkSpectrum β) 0 1

@[simp] theorem gaussianBulkSpectrum_charpoly (β : Beta) (N : ℕ) (ω : GaussianBulkSpace β) :
    ((gaussianBulkInput β).X N 0 ω).charpoly=
      ∏i,(Polynomial.X-Polynomial.C ((gaussianBulkSpectrum β).eigenvalue N ω i:ℂ)) := by
  simpa only [gaussianLinearPolynomial,evalMatrix,FreeAlgebra.lift_ι_apply] using
    (gaussianBulkSpectrum β).charpoly_eq N ω

@[simp] theorem gaussianBulkProcess_measure (β : Beta) (N : ℕ) (ω : GaussianBulkSpace β) :
    ((gaussianBulkProcess β).configuration N ω).measure=
      ∑i,Measure.dirac ((N:ℝ)*(gaussianBulkSpectrum β).eigenvalue N ω i) := by
  simpa only [scaledParticles,mul_one,sub_zero] using (gaussianBulkProcess β).measure_eq N ω

/-- A reference law must actually occur along Gaussian matrix sizes; its
hierarchy and integrability are additional proved properties of that limit. -/
structure GaussianBulkReference (β : Beta) where
  law : ProbabilityMeasure AnchoredCountingState
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  converges : WeakLawConverges (gaussianBulkMeasure β)
    (fun N=>scaledAnchoredState (gaussianBulkSpectrum β) 0 1 0 (gaussianBulkProcess β) (subsequence N))
    (law : Measure AnchoredCountingState)
  hierarchy : ExactAnchoredHierarchy (law : Measure AnchoredCountingState) β
  exponentialSquare : ∃a : ℝ,0<a ∧ Integrable
    (fun s : AnchoredCountingState=>Real.exp (a*‖s.val.2‖^2)) (law : Measure AnchoredCountingState)
  countMoments : ∀K : Set ℝ,IsCompact K→∀q : ℕ,
    Integrable (fun s : AnchoredCountingState=>(s.val.1.measure K).toReal^q) (law : Measure AnchoredCountingState)

/-- The finite Gaussian hierarchy constructs a genuine reference probability
law and all its compact count moments. -/
theorem exists_gaussianBulkReference (β : Beta)
    (h : ApproximateHierarchy (gaussianBulkMeasure β) β
      (scaledParticles (gaussianBulkSpectrum β) 0 1) 0) : Nonempty (GaussianBulkReference β) := by
  obtain ⟨ν,r,hr,hw,hh,he⟩ := exists_exact_anchoredLaw_of_hierarchy
    (gaussianBulkSpectrum β) 0 1 0 (gaussianBulkProcess β) h
  exact ⟨⟨ν,r,hr,hw,hh,he,fun K hK q=>anchored_compact_count_moments_of_hierarchy
    (gaussianBulkSpectrum β) 0 1 0 (gaussianBulkProcess β) h r ν hw hK q⟩⟩

namespace GaussianBulkReference
variable {β : Beta} (R : GaussianBulkReference β)

def countingLaw : ProbabilityMeasure LocalCountingMeasure := anchoredCountingLaw R.law

theorem vague_subsequence : VagueLawConverges (gaussianBulkMeasure β)
    (fun N=>(gaussianBulkProcess β).configuration (R.subsequence N))
    (R.countingLaw : Measure LocalCountingMeasure) :=
  vagueLawConverges_anchoredCountingLaw (gaussianBulkSpectrum β) 0 1 0 (gaussianBulkProcess β)
    R.subsequence R.law R.converges

theorem countingLaw_count_moments {K : Set ℝ} (hK : IsCompact K) (q : ℕ) :
    Integrable (fun ξ : LocalCountingMeasure=>(ξ.measure K).toReal^q)
      (R.countingLaw : Measure LocalCountingMeasure) := by
  apply (integrable_map_measure
    ((LocalCountingMeasure.measurable_compact_count hK).pow_const q).aestronglyMeasurable
    (measurable_fst.comp measurable_subtype_coe).aemeasurable).mpr
  exact R.countMoments K hK q

theorem compact_count_exponentialSquare {K : Set ℝ} (hK : IsCompact K) :
    ∃a : ℝ,0<a ∧ Integrable (fun ξ : LocalCountingMeasure=>Real.exp (a*(ξ.measure K).toReal^2))
      (R.countingLaw : Measure LocalCountingMeasure) := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  obtain ⟨u,hu,hi⟩ := integrable_exp_sq_compact_count_of_anchor (R.law : Measure AnchoredCountingState) hK ha he
  refine ⟨u,hu,?_⟩
  exact (integrable_map_measure
    (((LocalCountingMeasure.measurable_compact_count hK).pow_const 2).const_mul u).exp.aestronglyMeasurable
    (measurable_fst.comp measurable_subtype_coe).aemeasurable).mpr hi

/-- Full GUE convergence follows from the proved hierarchy uniqueness. -/
theorem gue_full_convergence (R : GaussianBulkReference .two)
    (h : ApproximateHierarchy (gaussianBulkMeasure .two) .two
      (scaledParticles (gaussianBulkSpectrum .two) 0 1) 0) :
    WeakLawConverges (gaussianBulkMeasure .two)
      (scaledAnchoredState (gaussianBulkSpectrum .two) 0 1 0 (gaussianBulkProcess .two))
      (R.law : Measure AnchoredCountingState) := by
  letI := gaussianBulkMeasure_probability .two
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  exact weakLawConverges_of_exactHierarchy_two (gaussianBulkSpectrum .two) 0 1 0
    (gaussianBulkProcess .two) h R.law R.hierarchy ha he

theorem gue_vague_full_convergence (R : GaussianBulkReference .two)
    (h : ApproximateHierarchy (gaussianBulkMeasure .two) .two
      (scaledParticles (gaussianBulkSpectrum .two) 0 1) 0) :
    VagueLawConverges (gaussianBulkMeasure .two) (gaussianBulkProcess .two).configuration
      (R.countingLaw : Measure LocalCountingMeasure) := by
  letI := gaussianBulkMeasure_probability .two
  exact vagueLawConverges_anchoredCountingLaw (gaussianBulkSpectrum .two) 0 1 0
    (gaussianBulkProcess .two) id R.law (R.gue_full_convergence h)

theorem gue_law_unique (R Q : GaussianBulkReference .two) : R.law=Q.law := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  obtain ⟨b,hb,hf⟩ := Q.exponentialSquare
  exact anchored_law_eq_of_exactHierarchy_two R.law Q.law R.hierarchy Q.hierarchy ha hb he hf

/-- The reference law has the actual mean measure dx/π. -/
theorem gue_meanCountingMeasure (R : GaussianBulkReference .two) :
    meanCountingMeasure (R.law : Measure AnchoredCountingState)=
      ENNReal.ofReal Real.pi⁻¹ • (volume : Measure ℝ) := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  exact meanCountingMeasure_eq_volume_div_pi R.law R.hierarchy ha he

theorem gue_lintegral_count (R : GaussianBulkReference .two) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ξ,ξ.measure A ∂(R.countingLaw : Measure LocalCountingMeasure))=
      ENNReal.ofReal Real.pi⁻¹*volume A := by
  obtain ⟨a,ha,he⟩ := R.exponentialSquare
  change (∫⁻ξ,ξ.measure A ∂Measure.map (fun s : AnchoredCountingState=>s.val.1)
    (R.law : Measure AnchoredCountingState))=_
  calc
    _ = ∫⁻s : AnchoredCountingState,s.val.1.measure A ∂R.law :=
      lintegral_map (LocalCountingMeasure.measurable_mass hA)
        (measurable_fst.comp measurable_subtype_coe)
    _ = _ := lintegral_count_eq_volume_div_pi R.law R.hierarchy ha he hA

end GaussianBulkReference
end PolynomialWigner
