import PolynomialWigner.FluctuationCenteredWords
import PolynomialWigner.FluctuationIteratedExpansion

/-! Exact singleton-row identities for the actual joint centered resolvent
moments, before any stochastic estimates are applied. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

theorem integral_list_map_sum {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (l : List κ) (F : κ → Ω → ℂ) (hF : ∀a∈l,Integrable (F a) μ) :
    (∫x,(l.map (fun a=>F a x)).sum ∂μ)=(l.map (fun a=>∫x,F a x ∂μ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add (hF a (by simp))
      (integrable_list_map_sum l F (fun b hb=>hF b (List.mem_cons_of_mem _ hb))),
      ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb))]

namespace FluctuationWord
variable {k d N : ℕ}
set_option maxHeartbeats 800000

def bundleExpectation (ν : EntryIndex k (N+1) → Measure ℂ)
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (fs : List (Factor (Fin (N+1)))) : ℂ :=
  ∫x,evalBundle (fun f=>centeredFactor ν P z φ f x) fs ∂Measure.pi ν

/-- Exact finite centered-product expansion at a singleton label. All
random functions here are built from the genuine principal resolvents. -/
theorem bundleExpectation_singleton_expansion
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (U : Finset (Fin (N+1))) (fs : List (Factor (Fin (N+1))))
    (a : Fin (N+1)) (hfs : SupportedBundle U fs) (ha : a∉U)
    (hlone : (fs.map Factor.root).count a=1)
    (hrawBase : ∀f∈fs,Integrable (rawFactor P z φ (f.deleteExcept a)) (Measure.pi ν))
    (hrawCorr : ∀f∈fs,∀t∈f.correctionsExcept a,
      Integrable (rawFactor P z φ t.2) (Measure.pi ν))
    (hbase : Integrable (fun x=>evalBundle (fun f=>centeredFactor ν P z φ f x)
      (deleteBundle a fs)) (Measure.pi ν))
    (hcorr : ∀t∈bundleCorrections a fs,Integrable
      (fun x=>evalBundle (fun f=>centeredFactor ν P z φ f x) t.2) (Measure.pi ν))
    (hcancel : ∀f∈fs,Integrable (fun x=>rawFactor P z φ f x*
      evalBundle (fun g=>centeredFactor ν P z φ g x) (deleteBundle a (fs.erase f))) (Measure.pi ν)) :
    bundleExpectation ν P z φ fs=
      ((bundleCorrections a fs).map (fun t=>(t.1:ℂ)*bundleExpectation ν P z φ t.2)).sum := by
  have hi : ∀ᵐx∂Measure.pi ν,∀f∈fs,
      centeredFactor ν P z φ f x=centeredFactor ν P z φ (f.deleteExcept a) x+
        ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*centeredFactor ν P z φ t.2 x)).sum := by
    have hh : ∀ᵐx∂Measure.pi ν,∀f∈fs.toFinset,
        centeredFactor ν P z φ f x=centeredFactor ν P z φ (f.deleteExcept a) x+
          ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*centeredFactor ν P z φ t.2 x)).sum := by
      rw [fs.toFinset.eventually_all]
      intro f hf
      have hf' := List.mem_toFinset.mp hf
      exact centeredFactor_delete_expansion_ae ν P hP z hz φ U a ha f
        (hfs f hf') (hrawBase f hf') (hrawCorr f hf')
    simpa only [List.mem_toFinset] using hh
  have he : (fun x=>evalBundle (fun f=>centeredFactor ν P z φ f x) fs) =ᵐ[Measure.pi ν]
      fun x=>evalBundle (fun f=>centeredFactor ν P z φ f x) (deleteBundle a fs)+
        ((bundleCorrections a fs).map
          (fun t=>(t.1:ℂ)*evalBundle (fun f=>centeredFactor ν P z φ f x) t.2)).sum := by
    filter_upwards [hi] with x hx
    exact evalBundle_delete_add_corrections (fun f=>centeredFactor ν P z φ f x) a fs hx
  have hci (t) (ht : t∈bundleCorrections a fs) :
      Integrable (fun x=>(t.1:ℂ)*evalBundle (fun f=>centeredFactor ν P z φ f x) t.2)
        (Measure.pi ν) := (hcorr t ht).const_mul _
  unfold bundleExpectation
  rw [integral_congr_ae he,integral_add hbase (integrable_list_map_sum _ _ hci),
    integral_centered_deleteBundle_eq_zero ν P z φ fs a hlone hcancel,zero_add,
    integral_list_map_sum _ _ hci]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact integral_const_mul _ _

end FluctuationWord
end PolynomialWigner
