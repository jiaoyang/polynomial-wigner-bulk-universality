import PolynomialWigner.FluctuationProductMoments

/-! Discharging every finite integrability premise in the exact singleton
identity from ordinary raw word moments. No averaging estimate is assumed. -/
noncomputable section
open MeasureTheory
namespace PolynomialWigner.FluctuationWord
variable {k d N : ℕ}
set_option maxHeartbeats 800000

theorem Factor.valid_deleteExcept_of_supported (U : Finset (Fin (N+1)))
    (a : Fin (N+1)) (f : Factor (Fin (N+1))) (ha : a∉U)
    (hf : ∀b∈f.word,b.Valid ∧ b.Supported U f.root) : (f.deleteExcept a).Valid := by
  unfold Factor.deleteExcept
  split_ifs with hroot
  · exact fun b hb=>(hf b hb).1
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hv,hs⟩ := hf c hc
    exact c.delete_valid a hv (c.fresh_of_supported U f.root a hs
      (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hroot,ha⟩))

theorem Factor.valid_correctionsExcept_of_supported (U : Finset (Fin (N+1)))
    (a : Fin (N+1)) (f : Factor (Fin (N+1))) (ha : a∉U)
    (hf : ∀b∈f.word,b.Valid ∧ b.Supported U f.root)
    (t : ℤ × Factor (Fin (N+1))) (ht : t∈f.correctionsExcept a) : t.2.Valid := by
  unfold Factor.correctionsExcept at ht
  split_ifs at ht with hroot
  · simp at ht
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact corrections_valid a f.word (fun b hb=>(hf b hb).1)
      (fun b hb=>b.fresh_of_supported U f.root a (hf b hb).2
        (by simp only [Finset.mem_insert]; exact not_or.mpr ⟨Ne.symm hroot,ha⟩)) s hs

/-- All actual singleton expansions are justified by raw polynomial-growth
moments; every conditional-product integrability condition is derived here. -/
theorem bundleExpectation_singleton_expansion_of_raw_moments
    (ν : EntryIndex k (N+1) → Measure ℂ) [∀i,IsProbabilityMeasure (ν i)]
    (P : Pencil k d) {p : NCPolynomial k} (hP : P.Realizes p)
    (z : ℂ) (hz : z.im≠0) (φ : InternalMatrix d →+ ℂ)
    (hraw : ∀f : Factor (Fin (N+1)),f.Valid →
      AllNormMoments (Measure.pi ν) (rawFactor P z φ f))
    (U : Finset (Fin (N+1))) (fs : List (Factor (Fin (N+1))))
    (a : Fin (N+1)) (hfs : SupportedBundle U fs) (ha : a∉U)
    (hlone : (fs.map Factor.root).count a=1) :
    bundleExpectation ν P z φ fs=
      ((bundleCorrections a fs).map (fun t=>(t.1:ℂ)*bundleExpectation ν P z φ t.2)).sum := by
  have hc (f : Factor (Fin (N+1))) (hf : f.Valid) :
      AllNormMoments (Measure.pi ν) (centeredFactor ν P z φ f) :=
    centeredFactor_allNormMoments ν P z φ f (hraw f hf)
  have hd (f : Factor (Fin (N+1))) (hf : f∈fs) : (f.deleteExcept a).Valid :=
    f.valid_deleteExcept_of_supported U a ha (hfs f hf)
  have hbasevalid (g) (hg : g∈deleteBundle a fs) : g.Valid := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact hd f hf
  apply bundleExpectation_singleton_expansion ν P hP z hz φ U fs a hfs ha hlone
  · exact fun f hf=>(hraw _ (hd f hf)).1
  · exact fun f hf t ht=>(hraw _ (f.valid_correctionsExcept_of_supported U a ha
      (hfs f hf) t ht)).1
  · exact integrable_list_complex_product (Measure.pi ν) (deleteBundle a fs) _
      (fun g hg=>hc g (hbasevalid g hg))
  · intro t ht
    exact integrable_list_complex_product (Measure.pi ν) t.2 _ (fun g hg=>
      hc g (fun b hb=>(supportedBundle_corrections U a fs hfs ha t ht g hg b hb).1))
  · intro f hf
    let l : List (Bool × Factor (Fin (N+1))) :=
      (false,f)::(deleteBundle a (fs.erase f)).map (fun g=>(true,g))
    let F : (Bool × Factor (Fin (N+1))) → (EntryIndex k (N+1) → ℂ) → ℂ :=
      fun t=>if t.1 then centeredFactor ν P z φ t.2 else rawFactor P z φ t.2
    have hi := integrable_list_complex_product (Measure.pi ν) l F (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simpa only [F,Bool.false_eq_true,↓reduceIte] using
          hraw f (fun b hb=>(hfs f hf b hb).1)
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        change u∈(fs.erase f).map (Factor.deleteExcept a) at hu
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
        exact hc _ (hd g (List.mem_of_mem_erase hg)))
    simpa only [l,F,List.map_cons,List.prod_cons,List.map_map,Function.comp_apply,
      Bool.false_eq_true,↓reduceIte,evalBundle] using hi

end PolynomialWigner.FluctuationWord
