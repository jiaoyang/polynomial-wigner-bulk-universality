import PolynomialWigner.TreeWalkPotential

/-! Exact expectations for genuinely paired original Wigner coordinates.
This is the probabilistic weight of a color-matched oriented tree walk;
the combinatorial orientation and matching premises remain explicit here. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)

/-- A paired off-diagonal upper entry contributes precisely N^-1. -/
theorem integral_upper_entry_mul_star {N : ℕ} (hN : 0<N)
    (a : EntryIndex k N) (ha : a.2.val.1<a.2.val.2) :
    (∫ω, W.X N a.1 ω a.2.val.1 a.2.val.2 *
      star (W.X N a.1 ω a.2.val.1 a.2.val.2) ∂μ)=(N:ℂ)⁻¹ := by
  rw [integral_independent_star_product
    (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
    (fun a => W.centered N a.1 a.2.val.1 a.2.val.2)]
  simp only [if_pos rfl,W.variance N hN a.1 a.2.val.1 a.2.val.2 ha,
    Complex.ofReal_inv,Complex.ofReal_natCast,↓reduceIte]

/-- Independence and the two marked multiplicities evaluate every oriented
paired word exactly; there is no Gaussian or Wick-rule assumption. -/
theorem integral_paired_mixedWord {N n : ℕ} (hN : 0<N)
    (f : Fin n → EntryIndex k N) (ε : Fin n → Bool)
    (hp : ∀a∈wordSupport f, nonstarMultiplicity f ε a=1)
    (hq : ∀a∈wordSupport f, starMultiplicity f ε a=1)
    (hoff : ∀a∈wordSupport f, a.2.val.1<a.2.val.2) :
    (∫ω, mixedWord f ε (fun a => W.X N a.1 ω a.2.val.1 a.2.val.2) ∂μ)=
      ((N:ℂ)⁻¹)^(wordSupport f).card := by
  simp_rw [mixedWord_eq_monomial]
  rw [integral_mixed_monomial
    (fun a : EntryIndex k N => fun ω => W.X N a.1 ω a.2.val.1 a.2.val.2)
    (fun a => W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)]
  calc
    _ = ∏a∈wordSupport f,(N:ℂ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro a ha
      simp only [hp a ha,hq a ha,pow_one]
      exact W.integral_upper_entry_mul_star hN a (hoff a ha)
    _ = _ := Finset.prod_const _

/-- In a paired word the number of independent coordinates is half its length. -/
theorem paired_word_support_card {N m : ℕ} (f : Fin (2*m) → EntryIndex k N)
    (ε : Fin (2*m) → Bool)
    (hp : ∀a∈wordSupport f, nonstarMultiplicity f ε a=1)
    (hq : ∀a∈wordSupport f, starMultiplicity f ε a=1) :
    (wordSupport f).card=m := by
  have hs := sum_wordMultiplicity f
  have he : (∑a∈wordSupport f,wordMultiplicity f a)=
      ∑_a∈wordSupport f,2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [← mixed_multiplicity_sum f ε a,hp a ha,hq a ha]
  rw [he] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  norm_cast at hs
  omega

/-- The contribution of a matched oriented leading walk is exactly N^-m. -/
theorem integral_coloredWalkWeight_of_pairing {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) (w : Fin (2*m+1) → Fin N)
    (hp : ∀a∈wordSupport (coloredWalkEntryLabel c w),
      nonstarMultiplicity (coloredWalkEntryLabel c w) (walkEntryConjugation w) a=1)
    (hq : ∀a∈wordSupport (coloredWalkEntryLabel c w),
      starMultiplicity (coloredWalkEntryLabel c w) (walkEntryConjugation w) a=1)
    (hoff : ∀a∈wordSupport (coloredWalkEntryLabel c w),a.2.val.1<a.2.val.2) :
    (∫ω, coloredWalkWeight (fun j => W.X N (c j) ω) w ∂μ)=((N:ℂ)⁻¹)^m := by
  simp_rw [W.coloredWalkWeight_eq_mixedWord]
  rw [W.integral_paired_mixedWord hN _ _ hp hq hoff,
    paired_word_support_card _ _ hp hq]


/-- Leading walks with a mismatched color on the two edge visits vanish;
matched leading walks have weight N^-m. Both orientation and diagonal-edge
exclusion are consequences of maximal vertex count. -/
theorem integral_leading_coloredWalkWeight {N m : ℕ} (hN : 0<N)
    (c : Fin (2*m) → Fin k) (w : Fin (2*m+1) → Fin N)
    (hg : SingletonFreeWalk w) (hv : (wordSupport w).card=m+1)
    (hc : w 0=w (Fin.last (2*m))) :
    (∫ω, coloredWalkWeight (fun j => W.X N (c j) ω) w ∂μ)=
      if ∀a∈wordSupport (coloredWalkEntryLabel c w),
        2≤wordMultiplicity (coloredWalkEntryLabel c w) a
      then ((N:ℂ)⁻¹)^m else 0 := by
  classical
  let f := coloredWalkEntryLabel c w
  let ε := walkEntryConjugation w
  let edge := fun j : Fin (2*m)=>orderedEdge (w j.castSucc) (w j.succ)
  by_cases hgood : ∀a∈wordSupport f,2≤wordMultiplicity f a
  · rw [if_pos hgood]
    have hor (a) (ha : a∈wordSupport f) :
        nonstarMultiplicity edge ε a.2.val=1 ∧ starMultiplicity edge ε a.2.val=1 := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
      have he : a.2.val∈walkEdges w := by
        have hje : orderedEdge (w j.castSucc) (w j.succ)=a.2.val :=
          congrArg (fun a : EntryIndex k N=>a.2.val) hj
        simpa only [walkEdges,Finset.mem_image,Finset.mem_univ,true_and] using Exists.intro j hje
      have hv' : (@wordSupport (Fin N) (LinearOrder.toDecidableEq) _ w).card=m+1 := by
        convert hv using 1 <;> congr 1 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
      have hh := leading_walk_oriented_multiplicity w hg hv' hc he
      convert hh using 1 <;> simp only [nonstarMultiplicity,starMultiplicity,edge,ε,walkEntryConjugation]
      all_goals
        apply Iff.of_eq
        congr 2
        ext t
        simp only [Finset.mem_filter]
    have hpair (a) (ha : a∈wordSupport f) :
        nonstarMultiplicity f ε a=1 ∧ starMultiplicity f ε a=1 := by
      have hp : nonstarMultiplicity f ε a≤nonstarMultiplicity edge ε a.2.val := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
        exact ⟨congrArg (fun a : EntryIndex k N=>a.2.val) hj.1,hj.2⟩
      have hq : starMultiplicity f ε a≤starMultiplicity edge ε a.2.val := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
        exact ⟨congrArg (fun a : EntryIndex k N=>a.2.val) hj.1,hj.2⟩
      obtain ⟨hop,hoq⟩ := hor a ha
      rw [hop] at hp
      rw [hoq] at hq
      have hs := mixed_multiplicity_sum f ε a
      have hg' := hgood a ha
      omega
    apply W.integral_coloredWalkWeight_of_pairing hN c w
      (fun a ha=>(hpair a ha).1) (fun a ha=>(hpair a ha).2)
    intro a ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
    have he : a.2.val∈walkEdges w := by
      have hje : orderedEdge (w j.castSucc) (w j.succ)=a.2.val :=
        congrArg (fun a : EntryIndex k N=>a.2.val) hj
      simpa only [walkEdges,Finset.mem_image,Finset.mem_univ,true_and] using Exists.intro j hje
    have hv' : (@wordSupport (Fin N) (LinearOrder.toDecidableEq) _ w).card=m+1 := by
      convert hv using 1 <;> congr 1 <;> ext a <;> simp only [wordSupport,Finset.mem_image]
    exact lt_of_le_of_ne a.2.property (leading_walk_loopfree w hg hv' _ he)
  · rw [if_neg hgood]
    push_neg at hgood
    obtain ⟨a,ha,hlt⟩ := hgood
    have hpos := wordMultiplicity_pos_of_mem f a ha
    have hcount : wordMultiplicity f a=1 := by omega
    simp_rw [W.coloredWalkWeight_eq_mixedWord]
    exact integral_mixedWord_zero_of_singleton
      (fun a : EntryIndex k N=>fun ω=>W.X N a.1 ω a.2.val.1 a.2.val.2)
      (fun a=>W.measurable_entry N a.1 a.2.val.1 a.2.val.2) (W.independent_entries N)
      (fun a=>W.centered N a.1 a.2.val.1 a.2.val.2) f ε a ha hcount

end WignerInput
end PolynomialWigner
