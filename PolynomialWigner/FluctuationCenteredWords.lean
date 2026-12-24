import PolynomialWigner.ActualFluctuationWords
import PolynomialWigner.FluctuationFactorExpansion
import PolynomialWigner.CoordinateBlockLinearity
import PolynomialWigner.IndependentWordMoments

/-! Genuine independent-row centering of the finite resolvent words. These
are observables of the original coordinate product measure, rather than
formal centered symbols. -/
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 800000
open MeasureTheory
namespace PolynomialWigner

theorem integrable_list_map_sum {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (l : List κ) (F : κ → Ω → ℂ) (hF : ∀a∈l,Integrable (F a) μ) :
    Integrable (fun x=>(l.map (fun a=>F a x)).sum) μ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (hF a (by simp)).add (ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb)))

theorem blockCentered_list_sum_ae {ι B κ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace B] (ν : ι → Measure B) [∀i,IsProbabilityMeasure (ν i)]
    (S : Finset ι) (l : List κ) (F : κ → (ι → B) → ℂ)
    (hF : ∀a∈l,Integrable (F a) (Measure.pi ν)) :
    blockCentered ν S (fun x=>(l.map (fun a=>F a x)).sum) =ᵐ[Measure.pi ν]
      fun x=>(l.map (fun a=>blockCentered ν S (F a) x)).sum := by
  induction l with
  | nil =>
    filter_upwards [] with x
    simp [blockCentered,blockAverage]
  | cons a l ih =>
    have hi := integrable_list_map_sum l F (fun b hb=>hF b (List.mem_cons_of_mem _ hb))
    filter_upwards [blockCentered_add_ae ν S (hF a (by simp)) hi,
      ih (fun b hb=>hF b (List.mem_cons_of_mem _ hb))] with x hx hy
    simpa only [List.map_cons,List.sum_cons,Pi.add_apply] using hx.trans (congrArg (blockCentered ν S (F a) x+·) hy)

namespace FluctuationWord
variable {k d N : ℕ}

def markedFunctional {R : Type*} [AddGroup R] (b : Bool) (φ : R →+ ℂ) : R →+ ℂ where
  toFun x := conjugateChoice b (φ x)
  map_zero' := by cases b <;> simp [conjugateChoice]
  map_add' := by intro x y; cases b <;> simp [conjugateChoice,map_add,star_add]

def rawFactor (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (f : Factor (Fin (N+1))) (x : EntryIndex k (N+1) → ℂ) : ℂ :=
  markedFunctional f.mark φ (eval (fun b=>coordinateAtom P z b x) f.word)

def centeredFactor (ν : EntryIndex k (N+1) → Measure ℂ)
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (f : Factor (Fin (N+1))) : (EntryIndex k (N+1) → ℂ) → ℂ :=
  blockCentered ν (incidentEntries f.root) (rawFactor P z φ f)

theorem rawFactor_delete_avoids (P : Pencil k d) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (a : Fin (N+1)) (f : Factor (Fin (N+1)))
    (hf : f.root≠a) :
    AvoidsCoordinates (incidentEntries a) (rawFactor P z φ (f.deleteExcept a)) := by
  intro x y hxy
  apply congrArg (markedFunctional _ φ)
  unfold Factor.deleteExcept
  rw [if_neg hf]
  apply congrArg List.prod
  apply List.map_congr_left
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have ha : a∈(c.delete a).deletedLabels := by cases c <;> simp [Atom.delete,Atom.deletedLabels]
  exact coordinateAtom_avoids_incident P z a (c.delete a) ha x y hxy

theorem centeredFactor_delete_avoids (ν : EntryIndex k (N+1) → Measure ℂ)
    [∀i,IsProbabilityMeasure (ν i)] (P : Pencil k d) (z : ℂ)
    (φ : InternalMatrix d →+ ℂ) (a : Fin (N+1)) (f : Factor (Fin (N+1)))
    (hf : f.root≠a) :
    AvoidsCoordinates (incidentEntries a) (centeredFactor ν P z φ (f.deleteExcept a)) :=
  blockCentered_preserves_avoids ν _ _ (rawFactor_delete_avoids P z φ a f hf)

/-- Exact linearized replacement before centering, including the conjugate
marks used in absolute even moments. -/
theorem rawFactor_delete_expansion (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (a : Fin (N+1)) (f : Factor (Fin (N+1)))
    (hv : ∀b∈f.word,b.Valid) (hfresh : Fresh a f.word) (x : EntryIndex k (N+1) → ℂ) :
    rawFactor P z φ f x=rawFactor P z φ (f.deleteExcept a) x+
      ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*rawFactor P z φ t.2 x)).sum := by
  by_cases hroot : f.root=a
  · simp [Factor.deleteExcept,Factor.correctionsExcept,hroot]
  · have h := eval_delete_add_corrections (fun b=>coordinateAtom P z b x) a f.word
      (fun b hb=>coordinateAtom_delete_expansion P hP z hz a b (hv b hb) (hfresh b hb) x)
    have hh := congrArg (markedFunctional f.mark φ) h
    rw [map_add,map_list_sum,List.map_map] at hh
    change rawFactor P z φ f x = _ at hh
    rw [hh]
    simp only [Factor.deleteExcept,Factor.correctionsExcept,hroot,if_false,List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    change markedFunctional f.mark φ ((t.1:InternalMatrix d)*eval _ t.2)=
      (t.1:ℂ)*markedFunctional f.mark φ (eval _ t.2)
    rw [←zsmul_eq_mul,AddMonoidHom.map_zsmul,zsmul_eq_mul]

/-- Genuine conditional centering preserves the finite resolvent expansion.
Only integrability of the displayed finite terms is required. -/
theorem centeredFactor_delete_expansion_ae
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (U : Finset (Fin (N+1))) (a : Fin (N+1)) (ha : a∉U)
    (f : Factor (Fin (N+1))) (hv : ∀b∈f.word,b.Valid ∧ b.Supported U f.root)
    (hbase : Integrable (rawFactor P z φ (f.deleteExcept a)) (Measure.pi ν))
    (hcorr : ∀t∈f.correctionsExcept a,Integrable (rawFactor P z φ t.2) (Measure.pi ν)) :
    centeredFactor ν P z φ f =ᵐ[Measure.pi ν] fun x=>
      centeredFactor ν P z φ (f.deleteExcept a) x+
      ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*centeredFactor ν P z φ t.2 x)).sum := by
  by_cases hr : f.root=a
  · simp [Factor.deleteExcept,Factor.correctionsExcept,hr]
  · have hfr : Fresh a f.word := fun b hb=>b.fresh_of_supported U f.root a (hv b hb).2
      (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hr,ha⟩)
    have he : rawFactor P z φ f = fun x=>rawFactor P z φ (f.deleteExcept a) x+
        ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*rawFactor P z φ t.2 x)).sum := by
      funext x
      exact rawFactor_delete_expansion P hP z hz φ a f (fun b hb=>(hv b hb).1) hfr x
    have hci (t) (ht : t∈f.correctionsExcept a) :
        Integrable (fun x=>(t.1:ℂ)*rawFactor P z φ t.2 x) (Measure.pi ν) :=
      (hcorr t ht).const_mul _
    have hsum := integrable_list_map_sum _ _ hci
    have hadd := blockCentered_add_ae ν (incidentEntries f.root) hbase hsum
    have hsum' := blockCentered_list_sum_ae ν (incidentEntries f.root)
      (f.correctionsExcept a) (fun t x=>(t.1:ℂ)*rawFactor P z φ t.2 x) hci
    unfold centeredFactor
    rw [he]
    filter_upwards [hadd,hsum'] with x hx hy
    simp only [Pi.add_apply] at hx
    change blockCentered ν (incidentEntries f.root)
      (rawFactor P z φ (f.deleteExcept a) + fun x=>
      ((f.correctionsExcept a).map (fun t=>(t.1:ℂ)*rawFactor P z φ t.2 x)).sum) x = _
    rw [hx,hy,Factor.root_deleteExcept]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    rw [blockCentered_const_mul]
    rw [(f.correctionsExcept_properties a t ht).1]

theorem exists_isolated_root {ι : Type*} [DecidableEq ι]
    (fs : List (Factor ι)) (a : ι) (ha : (fs.map Factor.root).count a=1) :
    ∃f∈fs,f.root=a ∧ ∀g∈fs.erase f,g.root≠a := by
  have hm : a∈fs.map Factor.root := List.count_pos_iff.mp (by omega)
  obtain ⟨f,hf,hroot⟩ := List.mem_map.mp hm
  refine ⟨f,hf,hroot,?_⟩
  have hp := ((List.perm_cons_erase hf).map Factor.root).count_eq a
  simp only [List.map_cons,List.count_cons,hroot,beq_self_eq_true,if_true] at hp
  have hz : (List.map Factor.root (fs.erase f)).count a=0 := by omega
  intro g hg hga
  have hm' : a∈List.map Factor.root (fs.erase f) := List.mem_map.mpr ⟨g,hg,hga⟩
  have hp' := List.count_pos_iff.mpr hm'
  omega

/-- The all-deleted term in a singleton-row expansion vanishes exactly.
The proof is an actual integral over the coordinate product law. -/
theorem integral_centered_deleteBundle_eq_zero
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) (z : ℂ) (φ : InternalMatrix d →+ ℂ)
    (fs : List (Factor (Fin (N+1)))) (a : Fin (N+1))
    (ha : (fs.map Factor.root).count a=1)
    (hInt : ∀f∈fs,Integrable (fun x=>rawFactor P z φ f x*
      evalBundle (fun g=>centeredFactor ν P z φ g x) (deleteBundle a (fs.erase f))) (Measure.pi ν)) :
    (∫x,evalBundle (fun f=>centeredFactor ν P z φ f x) (deleteBundle a fs) ∂Measure.pi ν)=0 := by
  obtain ⟨f,hf,hroot,hrest⟩ := exists_isolated_root fs a ha
  let H := fun x=>evalBundle (fun g=>centeredFactor ν P z φ g x) (deleteBundle a (fs.erase f))
  have hH : AvoidsCoordinates (incidentEntries a) H := by
    intro x y hxy
    simp only [H,evalBundle,deleteBundle,List.map_map,Function.comp_apply]
    apply congrArg List.prod
    apply List.map_congr_left
    intro g hg
    exact centeredFactor_delete_avoids ν P z φ a g (hrest g hg) x y hxy
  have he (x) : evalBundle (fun g=>centeredFactor ν P z φ g x) (deleteBundle a fs)=
      centeredFactor ν P z φ f x*H x := by
    have hp := ((List.perm_cons_erase hf).map
      (fun g=>centeredFactor ν P z φ (g.deleteExcept a) x)).prod_eq
    simpa only [List.map_cons,List.prod_cons,Factor.deleteExcept,hroot,if_true,
      evalBundle,deleteBundle,List.map_map,Function.comp_apply,H] using hp
  simp_rw [he]
  change (∫x,blockCentered ν (incidentEntries f.root) (rawFactor P z φ f) x*H x ∂Measure.pi ν)=0
  rw [hroot]
  exact integral_blockCentered_mul_eq_zero ν _ _ H hH (hInt f hf)

end FluctuationWord
end PolynomialWigner
