import PolynomialWigner.FluctuationSingletonIdentity
import PolynomialWigner.FluctuationWordStructure
import PolynomialWigner.FiniteProductHolder
import PolynomialWigner.CoordinateBlockMoments

/-! Actual dependent-product moment estimates used in fluctuation averaging.
Hölder is applied to the genuine conditional-centered coordinate observables. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
set_option maxHeartbeats 800000

/-- A convenient finite-moment predicate, with no independence assumption. -/
def AllNormMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℂ) : Prop :=
  Integrable F μ ∧ ∀q : ℕ,0<q → Integrable (fun x=>‖F x‖^q) μ

theorem integrable_list_complex_product {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (l : List κ) (F : κ → Ω → ℂ)
    (hF : ∀a∈l,AllNormMoments μ (F a)) :
    Integrable (fun x=>(l.map (fun a=>F a x)).prod) μ := by
  by_cases hl : l.length=0
  · have he : l=[] := List.length_eq_zero_iff.mp hl
    subst l
    simp
  · have he (x) : (l.map (fun a=>F a x)).prod=∏j:Fin l.length,F (l.get j) x := by
      conv_lhs => rw [←List.ofFn_get l]
      simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    simp_rw [he]
    exact integrable_finite_complex_product (Nat.pos_of_ne_zero hl) μ _
      (fun j=>(hF _ (List.get_mem _ _)).1.aestronglyMeasurable)
      (fun j=>(hF _ (List.get_mem _ _)).2 _ (Nat.pos_of_ne_zero hl))

theorem norm_integral_list_complex_product_le {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (l : List κ) (hl : 0<l.length) (F : κ → Ω → ℂ)
    (hm : ∀a∈l,AEStronglyMeasurable (F a) μ)
    (hi : ∀a∈l,Integrable (fun x=>‖F a x‖^l.length) μ)
    (B : κ → ℝ) (hB : ∀a∈l,0<B a)
    (hb : ∀a∈l,(∫x,‖F a x‖^l.length ∂μ)≤(B a)^l.length) :
    ‖∫x,(l.map (fun a=>F a x)).prod ∂μ‖≤(l.map B).prod := by
  have he (x) : (l.map (fun a=>F a x)).prod=∏j:Fin l.length,F (l.get j) x := by
    conv_lhs => rw [←List.ofFn_get l]
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  have hBprod : (l.map B).prod=∏j:Fin l.length,B (l.get j) := by
    conv_lhs => rw [←List.ofFn_get l]
    simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  simp_rw [he,hBprod]
  exact norm_integral_finite_complex_product_le hl μ _
    (fun j=>hm _ (List.get_mem _ _)) (fun j=>hi _ (List.get_mem _ _))
    _ (fun j=>hB _ (List.get_mem _ _)) (fun j=>hb _ (List.get_mem _ _))

namespace FluctuationWord
variable {k d N : ℕ}

def Factor.Valid (f : Factor (Fin (N+1))) : Prop := ∀b∈f.word,b.Valid

theorem centeredFactor_allNormMoments
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (f : Factor (Fin (N+1)))
    (h : AllNormMoments (Measure.pi ν) (rawFactor P z φ f)) :
    AllNormMoments (Measure.pi ν) (centeredFactor ν P z φ f) :=
  ⟨blockCentered_integrable ν _ h.1,
    fun q hq=>blockCentered_integrable_norm_pow ν _ q hq h.1 (h.2 q hq)⟩

/-- Ordinary Hölder bound: the singleton improvement is proved separately
by resolvent expansion and is not an assumption of this theorem. -/
theorem bundleExpectation_bound_of_factor_moments
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (fs : List (Factor (Fin (N+1)))) (hn : 0<fs.length)
    (B ψ : ℝ) (hB : 0<B) (hψ : 0<ψ)
    (hm : ∀f∈fs,AEStronglyMeasurable (centeredFactor ν P z φ f) (Measure.pi ν))
    (hi : ∀f∈fs,Integrable (fun x=>‖centeredFactor ν P z φ f x‖^fs.length) (Measure.pi ν))
    (hb : ∀f∈fs,(∫x,‖centeredFactor ν P z φ f x‖^fs.length ∂Measure.pi ν)≤
      (B*ψ^f.degree)^fs.length) :
    ‖bundleExpectation ν P z φ fs‖≤B^fs.length*ψ^(bundleDegree fs) := by
  have he : (fs.map (fun f=>B*ψ^f.degree)).prod=B^fs.length*ψ^(bundleDegree fs) := by
    clear hn hm hi hb
    induction fs with
    | nil => simp
    | cons f fs ih => simp only [List.map_cons,List.prod_cons,List.length_cons,
        bundleDegree_cons,pow_add,pow_succ]; rw [ih]; ring
  exact (norm_integral_list_complex_product_le (Measure.pi ν) fs hn _ hm hi
    (fun f=>B*ψ^f.degree) (fun _ _=>mul_pos hB (pow_pos hψ _)) hb).trans_eq he

end FluctuationWord
end PolynomialWigner
