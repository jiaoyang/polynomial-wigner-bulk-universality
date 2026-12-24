import PolynomialWigner.IndependentWordMoments
import PolynomialWigner.EntryTruncation

/-! Independent copies retain entrywise independence; their difference has
vanishing mixed moments of every odd total degree. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter
namespace PolynomialWigner

 theorem independent_pairs_on_product {ι Ω A : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : ι → Ω → A) (hf : ∀i,Measurable (f i)) (hi : iIndepFun f μ) :
    iIndepFun (fun i (x : Ω×Ω)=>(f i x.1,f i x.2)) (μ.prod μ) := by
  classical
  let F : Ω → (ι→A) := fun x i=>f i x
  have hF : Measurable F := measurable_pi_lambda _ hf
  let ν : ι → Measure A := fun i=>μ.map (f i)
  haveI (i : ι) : IsProbabilityMeasure (ν i) := isProbabilityMeasure_map (hf i).aemeasurable
  have hm : μ.map F=Measure.pi ν := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i=>(hf i).aemeasurable)).mp hi
  have hmarg (i : ι) : (μ.prod μ).map (fun x=>(f i x.1,f i x.2))=(ν i).prod (ν i) :=
    (Measure.map_prod_map μ μ (hf i) (hf i)).symm
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i=>((hf i).comp measurable_fst |>.prodMk ((hf i).comp measurable_snd)).aemeasurable)).mpr
  change (μ.prod μ).map (fun x i=>(f i x.1,f i x.2)) =
    Measure.pi (fun i=>(μ.prod μ).map (fun x=>(f i x.1,f i x.2)))
  simp_rw [hmarg]
  let e := MeasurableEquiv.arrowProdEquivProdArrow A A ι
  have he := (MeasurePreserving.symm e (measurePreserving_arrowProdEquivProdArrow A A ι ν ν)).map_eq
  calc
    _ = ((μ.prod μ).map (Prod.map F F)).map e.symm := by
      rw [Measure.map_map e.symm.measurable (hF.prodMap hF)]
      rfl
    _ = ((Measure.pi ν).prod (Measure.pi ν)).map e.symm := by
      rw [←Measure.map_prod_map μ μ hF hF,hm]
    _ = _ := he

theorem integrable_copy_fst {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedField 𝕜]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → 𝕜} (hf : Integrable f μ) :
    Integrable (fun x : Ω×Ω=>f x.1) (μ.prod μ) := by
  simpa using hf.mul_prod (integrable_const (1:𝕜))

theorem integrable_copy_snd {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedField 𝕜]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → 𝕜} (hf : Integrable f μ) :
    Integrable (fun x : Ω×Ω=>f x.2) (μ.prod μ) := by
  simpa using (integrable_const (1:𝕜)).mul_prod hf

def symmetrizedEntry {Ω : Type*} (f : Ω → ℂ) (x : Ω×Ω) : ℂ := f x.1-f x.2

theorem integral_symmetrized_mixed_power_zero_of_odd {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) (p q : ℕ) (h : Odd (p+q)) :
    (∫x,symmetrizedEntry f x^p*star (symmetrizedEntry f x)^q ∂μ.prod μ)=0 := by
  have he (x : Ω×Ω) :
      symmetrizedEntry f x.swap^p*star (symmetrizedEntry f x.swap)^q =
      -(symmetrizedEntry f x^p*star (symmetrizedEntry f x)^q) := by
    have hh : symmetrizedEntry f x.swap= -(symmetrizedEntry f x) := by
      simp only [symmetrizedEntry,Prod.fst_swap,Prod.snd_swap]
      ring
    rw [hh,star_neg,neg_pow,neg_pow]
    calc
      _ = (-1:ℂ)^(p+q)*(symmetrizedEntry f x^p*star (symmetrizedEntry f x)^q) := by rw [pow_add];ring
      _ = _ := by rw [h.neg_one_pow];ring
  have hi := integral_prod_swap (μ:=μ) (ν:=μ)
    (fun x : Ω×Ω=>symmetrizedEntry f x^p*star (symmetrizedEntry f x)^q)
  change (∫x,symmetrizedEntry f x.swap^p*star (symmetrizedEntry f x.swap)^q ∂μ.prod μ)=_ at hi
  simp_rw [he] at hi
  rw [integral_neg] at hi
  linear_combination -(1/2:ℂ)*hi

theorem integrable_symmetrizedEntry {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Integrable f μ) :
    Integrable (symmetrizedEntry f) (μ.prod μ) :=
  (integrable_copy_fst hf).sub (integrable_copy_snd hf)

theorem integrable_norm_symmetrizedEntry_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Measurable f)
    {R : ℝ} (hR : 0≤R) (hb : ∀x,‖f x‖≤R) (p : ℕ) :
    Integrable (fun x=>‖symmetrizedEntry f x‖^p) (μ.prod μ) := by
  apply (integrable_const ((2*R)^p)).mono'
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const p).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (by dsimp only [Function.comp_def]; linarith [hb x.1,hb x.2])) p

theorem integral_norm_symmetrizedEntry_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} (hf : Measurable f)
    (h2 : Integrable (fun x=>‖f x‖^2) μ) {R : ℝ} (hR : 0≤R)
    (hb : ∀x,‖f x‖≤R) :
    (∫x,‖symmetrizedEntry f x‖^2 ∂μ.prod μ)≤4*∫x,‖f x‖^2 ∂μ := by
  calc
    _ ≤ ∫x : Ω×Ω,2*(‖f x.1‖^2+‖f x.2‖^2) ∂μ.prod μ := by
      apply integral_mono (integrable_norm_symmetrizedEntry_pow hf hR hb 2)
        (((integrable_copy_fst h2).add (integrable_copy_snd h2)).const_mul 2)
      intro x
      dsimp only [Pi.add_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖f x.1‖-‖f x.2‖)])
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_copy_fst h2) (integrable_copy_snd h2)]
      rw [integral_fun_fst (fun x=>‖f x‖^2),integral_fun_snd (fun x=>‖f x‖^2)]
      simp only [measureReal_univ_eq_one,one_smul]
      ring

end PolynomialWigner
