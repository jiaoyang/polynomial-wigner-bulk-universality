import PolynomialWigner.SharpEntrywiseRectangle
import PolynomialWigner.SharpEntrywisePowerBudget
import PolynomialWigner.RegularRectangleRestriction
import PolynomialWigner.WeakOrdinaryLocalLaw

/-! The original Wigner sources sharpen the proved weak local law to the
optimal entrywise square-root scale, uniformly on the continuous rectangle. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

 def SharpOrdinaryEntrywiseLaw (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ : ℝ) : Prop :=
  ∀γ : ℝ,0 < γ→γ ≤ 1→∀ε : ℝ,0 < ε→∀s : ℝ,0 < s→∀ᶠ N : ℕ in atTop,
    μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ ((N+1:ℕ):ℝ)^(γ-1) ≤ z.im ∧ z.im ≤ 1 ∧
      ((N+1:ℕ):ℝ)^ε/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt z.im) <
        P.entrywiseDysonError D z (fun r=>W.X (N+1) r ω)} ≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s))

namespace WignerInput
variable (W : WignerInput k β Ω μ)

theorem sharp_ordinary_entrywise_law_on_rectangle (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (hweak : WeakOrdinaryEntrywiseLaw W P D E R.width)
    (hcoeff : ∀e : ℝ,0 < e→Nonempty (UniformSchurCoefficientEvent W P e)) :
    SharpOrdinaryEntrywiseLaw W P D E R.width := by
  classical
  intro γ hγ hγone ε hε s hs
  let e := min (ε/8) (γ/256)
  have he : 0 < e := by dsimp [e]; positivity
  have heγ : e ≤ γ/256 := min_le_right _ _
  have heε : 2*e < ε := by have hh := min_le_left (ε/8) (γ/256); dsimp [e]; linarith
  obtain ⟨O⟩ := hcoeff e he
  obtain ⟨r,hr,hr1,hInv,hStable⟩ := R.exists_sharp_radius
  have htweak : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)^(-(γ/16))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < γ/16)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hwr := htweak.eventually (gt_mem_nhds hr)
  have hbC := eventually_sharp_coefficient_le heε
    (P.sharpEntrywiseConstant R.bound R.bound R.inverseConstant) (by norm_num : (0:ℝ) < 1/2)
  have hbmesh := eventually_sharp_rectangleMesh_le hγ hγone he.le heγ R.lipschitz_pos.le
    (2*R.width+1) (by norm_num : (0:ℝ) < 1/2)
  let ι := fun N=>Fin (ordinaryMesh N+1) × Fin (ordinaryMesh N+1)
  let z := fun N (j : ι N)=>spectralGridPoint (E-R.width) (E+R.width)
    (ordinaryLowerHeight γ N) 1 (ordinaryMesh N) (ordinaryMesh N) j
  have hcard : ∀ᶠ N : ℕ in atTop,(Fintype.card (ι N):ℝ) ≤ (4*2^(2*(5+1)):ℝ)*(N:ℝ)^(2*(5+1)) :=
    eventually_polynomialSpectralGridIndex_card_le 5 1
  have htail : 0 < 2*s+2 := by linarith
  have hcon := W.schurConcentrationAt_uniform_grid P ι z (2*(5+1)) (4*2^(2*(5+1)))
    (by positivity) hcard e (2*s+2) he htail
  filter_upwards [hwr,hbC,hbmesh,hcon,O.tail (2*s+2) htail,
    hweak γ hγ hγone (2*s+2) htail,eventually_ge_atTop 2] with N hwr hbC hbmesh hc ho hw hN
  have hn : (1:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hnp : (0:ℝ) < (N+1:ℕ) := by positivity
  have ht : 0 < ordinaryLowerHeight γ N := by unfold ordinaryLowerHeight; positivity
  have ht1 : ordinaryLowerHeight γ N ≤ 1 := by
    unfold ordinaryLowerHeight
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hnt : 1 ≤ ((N+1:ℕ):ℝ)*ordinaryLowerHeight γ N := by
    unfold ordinaryLowerHeight
    calc
      1 ≤ ((N+1:ℕ):ℝ)^γ := Real.one_le_rpow hn hγ.le
      _ = _ := by
        conv_lhs => rw [show γ=1+(γ-1) by ring,Real.rpow_add hnp,Real.rpow_one]
  have hA : 1 ≤ ((N+1:ℕ):ℝ)^e := Real.one_le_rpow hn he.le
  have hmesh : 0 < ordinaryMesh N := by unfold ordinaryMesh; positivity
  let B : Set Ω := {ω | ∃w : ℂ,|w.re-E| ≤ R.width ∧ ordinaryLowerHeight γ N ≤ w.im ∧ w.im ≤ 1 ∧
    ((N+1:ℕ):ℝ)^(-(γ/16)) < P.entrywiseDysonError D w (fun r=>W.X (N+1) r ω)}
  let C : Set Ω := {ω | ¬∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) ((N:ℝ)^e) ω}
  have hfail : {ω | ∃w : ℂ,|w.re-E| ≤ R.width ∧ ordinaryLowerHeight γ N ≤ w.im ∧ w.im ≤ 1 ∧
      ((N+1:ℕ):ℝ)^ε/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt w.im) <
        P.entrywiseDysonError D w (fun r=>W.X (N+1) r ω)} ⊆ ((O.good N)ᶜ∪B)∪C := by
    intro ω hω
    apply Classical.byContradiction
    intro hnot
    have hgood : ω∈O.good N := by
      apply Classical.byContradiction
      intro hh
      exact hnot (Or.inl (Or.inl hh))
    have hconGood : ∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) (((N+1:ℕ):ℝ)^e) ω := by
      have hraw : ∀j : ι N,W.SchurConcentrationAt (N:=N) P (z N j) ((N:ℝ)^e) ω := by
        apply Classical.byContradiction
        intro hh
        exact hnot (Or.inr hh)
      intro j
      apply (hraw j).mono W
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ N) he.le
    have hweakGood : ∀j : ι N,P.entrywiseDysonError D (z N j) (fun r=>W.X (N+1) r ω) ≤ r := by
      intro j
      have hz := spectralGridPoint_mem (show E-R.width ≤ E+R.width by linarith [R.width_pos]) ht1 hmesh hmesh j
      have hh : P.entrywiseDysonError D (z N j) (fun r=>W.X (N+1) r ω) ≤ ((N+1:ℕ):ℝ)^(-(γ/16)) := by
        apply le_of_not_gt
        intro hh
        apply hnot
        exact Or.inl (Or.inr ⟨z N j,(abs_le).mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
          hz.2.1,hz.2.2,hh⟩)
      exact hh.trans hwr.le
    obtain ⟨S,hSD,hSV⟩ := O.full N ω hgood
    have hminor (i : Fin (N+1)) := O.minor N (by omega : 0 < N) i ω hgood
    choose T hTD hTV using hminor
    have hresult := W.sharp_entrywise_rectangle P hP D E R ω (ordinaryLowerHeight γ N)
      (((N+1:ℕ):ℝ)^e) r ht ht1 hnt hA hr.le hr1 (ordinaryMesh N) hmesh
      hInv hStable S hSD hSV T hTD hTV hconGood hweakGood
    obtain ⟨w,hre,him,hupper,hbad⟩ := hω
    have hwrect : w∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1 :=
      ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,him,hupper⟩
    have hbmesh' : rectangleLipschitzScale ((N+1:ℕ):ℝ) (ordinaryLowerHeight γ N)
        (((N+1:ℕ):ℝ)^e) R.lipschitz*((2*R.width+1)/(ordinaryMesh N:ℝ)) ≤
        (1/2)*((N+1:ℕ):ℝ)^(-1/2:ℝ) := by
      convert hbmesh using 1
      simp only [ordinaryLowerHeight,ordinaryMesh,Nat.cast_pow]
      ring
    have hbound := sharp_scale_sum_le hn (ht.trans_le him) hupper hε.le hbC hbmesh'
    exact (not_lt_of_ge ((hresult w hwrect).trans hbound)) hbad
  have hshift : ENNReal.ofReal (((N+1:ℕ):ℝ)^(-(2*s+2))) ≤ ENNReal.ofReal ((N:ℝ)^(-(2*s+2))) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_nonpos (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast Nat.le_succ N) (by linarith)
  have hsum := (measure_union_le ((O.good N)ᶜ∪B) C).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (ho.trans hshift) (hw.trans hshift))) hc)
  exact (measure_mono hfail).trans (hsum.trans (three_ennreal_tail_le_shifted hN hs.le))

 theorem sharp_ordinary_entrywise_law_of_weak (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E δ : ℝ) (hδ : 0 < δ)
    (hR : ConditionR D E) (hHol : UpperHolomorphic D)
    (hweak : WeakOrdinaryEntrywiseLaw W P D E δ)
    (hcoeff : ∀e : ℝ,0 < e→Nonempty (UniformSchurCoefficientEvent W P e)) :
    ∃δ' : ℝ,0 < δ' ∧ SharpOrdinaryEntrywiseLaw W P D E δ' := by
  obtain ⟨R⟩ := conditionR_regularRectangleControl D E hR hHol
  let δ' := min δ R.width
  have hδ' : 0 < δ' := lt_min hδ R.width_pos
  let R' := R.restrict δ' hδ' (min_le_right _ _)
  refine ⟨δ',hδ',W.sharp_ordinary_entrywise_law_on_rectangle P hP D E R' ?_ hcoeff⟩
  intro γ hγ hγone s hs
  filter_upwards [hweak γ hγ hγone s hs] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,hre,hrest⟩
  exact ⟨z,hre.trans (min_le_left _ _),hrest⟩

end WignerInput
end PolynomialWigner
