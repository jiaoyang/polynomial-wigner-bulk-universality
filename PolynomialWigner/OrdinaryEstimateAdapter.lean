import PolynomialWigner.SharpOrdinaryEvents
import PolynomialWigner.MinorSharpPowerBounds
import PolynomialWigner.VariableOrdinaryResolventEvent

/-! The event interface used in the two-resolvent/hierarchy argument follows
from the proved sharp entrywise law and an explicit optimal averaged law.
Measurable hulls preserve the failure probabilities of continuum events. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

section OperatorNorm
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
 theorem internal_operator_norm_le_entry_bound (A : InternalMatrix d) (r : ℝ) (hr : 0 ≤ r)
    (hA : ∀i j,‖A i j‖ ≤ r) : ‖A‖ ≤ (d+1:ℝ)*r := by
  apply matrix_opNorm_le_row_sum A _ (by positivity)
  intro i
  calc
    ∑j,‖A i j‖ ≤ ∑_j : Fin (d+1),r := Finset.sum_le_sum (fun j _=>hA i j)
    _ = _ := by simp [Nat.cast_add,Nat.cast_one]
end OperatorNorm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

 def OptimalAveragedStripLaw (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ : ℝ) : Prop :=
  ∀γ : ℝ,0 < γ→γ ≤ 1→∀ε : ℝ,0 < ε→∀s : ℝ,0 < s→∀ᶠ N : ℕ in atTop,
    μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
      (N:ℝ)^ε/((N:ℝ)*|z.im|) < ‖P.resolventMean z (fun r=>W.X N r ω)-D.M z‖} ≤
        ENNReal.ofReal ((N:ℝ)^(-s))

 theorem ordinaryEstimateEvent_of_sharp_and_averaged
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P) (E δ : ℝ) (hδ : 0 < δ)
    (hsharp : SharpOrdinaryEntrywiseLaw W P D E δ)
    (havg : OptimalAveragedStripLaw W P D E δ)
    (m : ℝ) (hm : 0 ≤ m)
    (hM : ∀z : ℂ,|z.re-E| ≤ δ→0 < |z.im|→|z.im| ≤ 1→‖D.M z‖ ≤ m)
    (η : ℕ→ℝ) (hη : ∀N,0 < η N) (γ : ℝ) (hγ : 0 < γ) (hγone : γ ≤ 1)
    (hgeometry : ∀ᶠ N : ℕ in atTop,2*η N ≤ δ ∧ 2*η N ≤ 1 ∧ (N:ℝ)^(γ-1) ≤ η N/2)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Nonempty (OrdinaryResolventEstimateEvent W P D E η ((d+1:ℝ)*(1+m)) ρ) := by
  classical
  let u := min (ρ/2) (γ/4)
  have hu : 0 < u := by dsimp [u]; positivity
  have huρ : u < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have huγ : u-γ/2 ≤ 0 := by have hh := min_le_right (ρ/2) (γ/4); dsimp [u]; linarith
  let Ready := fun N : ℕ=>1 ≤ N ∧ 2*η N ≤ δ ∧ 2*η N ≤ 1 ∧
    (N:ℝ)^(γ-1) ≤ η N/2 ∧ (d+1:ℝ)*(N:ℝ)^u ≤ (N:ℝ)^ρ
  have hready : ∀ᶠ N : ℕ in atTop,Ready N := by
    filter_upwards [hgeometry,eventually_nat_rpow_mul_constant_le huρ (d+1),eventually_ge_atTop 1]
      with N hgeo hc hn
    exact ⟨hn,hgeo.1,hgeo.2.1,hgeo.2.2,hc⟩
  let B := fun N : ℕ=>{ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
    (N:ℝ)^u/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) < P.entrywiseDysonError D z (fun r=>W.X N r ω)}
  let A := fun N : ℕ=>{ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
    (N:ℝ)^u/((N:ℝ)*|z.im|) < ‖P.resolventMean z (fun r=>W.X N r ω)-D.M z‖}
  let G := fun N : ℕ=>if Ready N then (toMeasurable μ (B N∪A N))ᶜ else ∅
  have hg (N : ℕ) (ω : Ω) (hω : ω∈G N) : Ready N ∧ ω∉B N ∧ ω∉A N := by
    have hr : Ready N := by
      by_contra hh
      simpa only [G,if_neg hh,Set.mem_empty_iff_false] using hω
    refine ⟨hr,?_,?_⟩
    · intro hh
      exact (show ω∉toMeasurable μ (B N∪A N) from by simpa only [G,if_pos hr,Set.mem_compl_iff] using hω)
        (subset_toMeasurable μ _ (Or.inl hh))
    · intro hh
      exact (show ω∉toMeasurable μ (B N∪A N) from by simpa only [G,if_pos hr,Set.mem_compl_iff] using hω)
        (subset_toMeasurable μ _ (Or.inr hh))
  have hpoint (N : ℕ) (ω : Ω) (hω : ω∈G N) (z : ℂ)
      (hre : |z.re-E| ≤ δ) (him : (N:ℝ)^(γ-1) ≤ |z.im|) (hupper : |z.im| ≤ 1) :
      P.entrywiseDysonError D z (fun r=>W.X N r ω) ≤ (N:ℝ)^u/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) ∧
      ‖P.resolventMean z (fun r=>W.X N r ω)-D.M z‖ ≤ (N:ℝ)^u/((N:ℝ)*|z.im|) := by
    have hh := hg N ω hω
    exact ⟨le_of_not_gt (fun h=>hh.2.1 ⟨z,hre,him,hupper,h⟩),
      le_of_not_gt (fun h=>hh.2.2 ⟨z,hre,him,hupper,h⟩)⟩
  have hsigned (N : ℕ) (ω : Ω) (hω : ω∈G N) (s : Bool) :
      |(schurSignedParameter E (η N) s).re-E| ≤ δ ∧
      (N:ℝ)^(γ-1) ≤ |(schurSignedParameter E (η N) s).im| ∧
      |(schurSignedParameter E (η N) s).im| ≤ 1 := by
    have hh := (hg N ω hω).1
    have ha : |(schurSignedParameter E (η N) s).im|=η N := by
      cases s <;> simp [schurSignedParameter,abs_of_pos (hη N)]
    refine ⟨?_,?_,?_⟩
    · cases s <;> simpa [schurSignedParameter] using hδ.le
    · rw [ha]; linarith [hh.2.2.2.1,hη N]
    · rw [ha]; linarith [hh.2.2.1]
  refine ⟨{
    good := G
    measurable_good := fun N=>by dsimp [G]; split_ifs; exact (measurableSet_toMeasurable μ _).compl; exact MeasurableSet.empty
    tail := ?_
    single := ?_
    offdiagonal := ?_
    averaged := ?_ }⟩
  · intro q
    have hq : (0:ℝ) < (q+1:ℕ) := by positivity
    filter_upwards [hready,hsharp.signed_physicalTail hγ hγone hu hq,
      havg γ hγ hγone u hu ((q+1:ℕ):ℝ) hq,eventually_ge_atTop 2] with N hr hb ha hn
    simp only [G,if_pos hr,compl_compl,measure_toMeasurable]
    apply (measure_union_le _ _).trans ((add_le_add hb ha).trans ?_)
    have hh := two_polynomial_tails_le hn (q:ℝ)
    have hnp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [show (q:ℝ)+1=((q+1:ℕ):ℝ) by simp] at hh
    simpa only [Real.rpow_neg hnp.le,Real.rpow_natCast] using hh
  · intro N hN ω hω s i j
    have hh := hsigned N ω hω s
    have hp := (hpoint N ω hω _ hh.1 hh.2.1 hh.2.2).1
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have him : 0 < |(schurSignedParameter E (η N) s).im| := (Real.rpow_pos_of_pos hn _).trans_le hh.2.1
    have he : P.entrywiseDysonError D (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) ≤ 1 :=
      hp.trans ((squareRootScale_le_lowerHeight hn hh.2.1).trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 huγ))
    have hMz := hM _ hh.1 him hh.2.2
    have hi := P.entry_error_le D (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j
    have hblock : ‖P.physicalResolvent (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j‖ ≤ 1+m := by
      by_cases hij : i=j
      · subst j
        simp only [ite_true] at hi
        have ht := norm_add_le (P.physicalResolvent (schurSignedParameter E (η N) s)
          (fun r=>W.X N r ω) i i-D.M (schurSignedParameter E (η N) s)) (D.M (schurSignedParameter E (η N) s))
        rw [sub_add_cancel] at ht
        exact ht.trans (add_le_add (hi.trans he) hMz)
      · simp only [hij,ite_false,sub_zero] at hi
        exact (hi.trans he).trans (by linarith)
    exact internal_operator_norm_le_entry_bound _ _ (by positivity)
      (fun a b=>(Matrix.norm_entry_le_entrywise_sup_norm _).trans hblock)
  · intro N hN ω hω s i j hij
    have hh := hsigned N ω hω s
    have hp := (hpoint N ω hω _ hh.1 hh.2.1 hh.2.2).1
    have hi := P.entry_error_le D (schurSignedParameter E (η N) s) (fun r=>W.X N r ω) i j
    simp only [hij,ite_false,sub_zero] at hi
    have ha : |(schurSignedParameter E (η N) s).im|=η N := by
      cases s <;> simp [schurSignedParameter,abs_of_pos (hη N)]
    rw [ha] at hp
    apply (internal_operator_norm_le_entry_bound _ _ (by positivity)
      (fun a b=>(Matrix.norm_entry_le_entrywise_sup_norm _).trans (hi.trans hp))).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (hg N ω hω).1.2.2.2.2 (by positivity)
  · intro N hN ω hω w hw hi
    have hr := (hg N ω hω).1
    have hre : |w.re-E| ≤ δ := by
      have hh := Complex.abs_re_le_norm (w-(E:ℂ))
      simp only [Complex.sub_re,Complex.ofReal_re] at hh
      exact (hh.trans hw.le).trans hr.2.1
    have him : (N:ℝ)^(γ-1) ≤ |w.im| := hr.2.2.2.1.trans hi
    have hu : |w.im| ≤ 1 := by
      have hh := Complex.abs_im_le_norm (w-(E:ℂ))
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at hh
      exact (hh.trans hw.le).trans hr.2.2.1
    have hp := (hpoint N ω hω w hre him hu).2
    apply (internal_operator_norm_le_entry_bound _ _ (by positivity)
      (fun a b=>(Matrix.norm_entry_le_entrywise_sup_norm _).trans hp)).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hr.2.2.2.2 (by positivity)

end PolynomialWigner
