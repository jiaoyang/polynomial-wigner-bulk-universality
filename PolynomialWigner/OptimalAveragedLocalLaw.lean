import PolynomialWigner.MinimalFluctuationSource
import PolynomialWigner.AveragedDysonEntrywise
import PolynomialWigner.AveragedSpectralNet
import PolynomialWigner.AveragedPowerBudget
import PolynomialWigner.OptimalAveragedReflection
import PolynomialWigner.RegularRectangleRestriction

/-! The optimal averaged ordinary local law is obtained from actual
fluctuation averaging, sharp entrywise control, stability, and a finite
spectral grid. Every source and continuum estimate is proved. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace WignerInput
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1600000

 theorem optimal_averaged_law_on_rectangle (P : Pencil k d) {p : NCPolynomial k}
    (hP : P.Realizes p) (D : DysonData P) (E : ℝ) (R : RegularRectangleControl D E)
    (C : FluctuationAnalyticControl W P D E) (hwidth : R.width ≤ C.width)
    (hsharp : SharpOrdinaryEntrywiseLaw W P D E R.width) :
    UpperOptimalAveragedStripLaw W P D E R.width := by
  classical
  intro γ hγ hγone ε hε s hs
  let e := min (ε/8) (γ/8)
  have he : 0 < e := by dsimp [e]; positivity
  have heγ : e-γ/2 < 0 := by have hh := min_le_right (ε/8) (γ/8); dsimp [e]; linarith
  have heε : 2*e < ε := by have hh := min_le_left (ε/8) (γ/8); dsimp [e]; linarith
  obtain ⟨r,hr,hr1,hInv,hStable⟩ := R.exists_sharp_radius
  have hwr : ∀ᶠN : ℕ in atTop,((N+1:ℕ):ℝ)^(e-γ/2) ≤ r := by
    simpa only [one_mul] using (tendsto_add_atTop_nat 1).eventually
      (eventually_nat_rpow_negative_small heγ 1 hr)
  let K := 2*R.bound*(d+1:ℝ)^2*R.bound*
    (R.bound+‖P.varianceCLM‖*(R.bound+1+2*(d+1:ℝ)^2*R.inverseConstant)*R.bound+
      (2*(d+1:ℝ)^2*R.inverseConstant^2+‖P.varianceCLM‖))
  have hK : 0 ≤ K := by
    have hm := R.bound_pos.le
    have hQ := R.inverseConstant_pos.le
    dsimp [K]
    positivity
  have hcoef := eventually_sharp_coefficient_le heε (2*K) (by norm_num : (0:ℝ)<1/2)
  have hmeshBudget := eventually_averaged_rectangleMesh_le (R.bound+1) R.lipschitz (2*R.width+1)
    R.lipschitz_pos.le (by have hh:=R.width_pos.le; positivity) (by norm_num : (0:ℝ)<1/2)
  let I := fun N=>Fin (ordinaryMesh N+1)×Fin (ordinaryMesh N+1)
  let z := fun N (j : I N)=>spectralGridPoint (E-R.width) (E+R.width)
    (ordinaryLowerHeight γ N) 1 (ordinaryMesh N) (ordinaryMesh N) j
  have ht (N : ℕ) : 0 < ordinaryLowerHeight γ N := by unfold ordinaryLowerHeight; positivity
  have ht1 (N : ℕ) : ordinaryLowerHeight γ N ≤ 1 := by
    unfold ordinaryLowerHeight
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)) (by linarith)
  have hmesh (N : ℕ) : 0 < ordinaryMesh N := by unfold ordinaryMesh; positivity
  have hz (N : ℕ) (j : I N) : z N j∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1 :=
    spectralGridPoint_mem (by linarith [R.width_pos]) (ht1 N) (hmesh N) (hmesh N) j
  let S := fun N (j : I N)=>{ω | ((N+1:ℕ):ℝ)^(2*e)/(((N+1:ℕ):ℝ)*(z N j).im)<
    ‖blockVectorMean (fun i : Fin (N+1)=>W.centeredSchurInverse P (z N j) i ω)‖}
  have hcard : ∀ᶠN : ℕ in atTop,(Fintype.card (I N):ℝ) ≤
      (4*2^(2*(5+1)):ℝ)*(N+1:ℝ)^(2*(5+1)) := by
    filter_upwards [eventually_polynomialSpectralGridIndex_card_le 5 1] with N hN
    apply hN.trans
    gcongr
    exact_mod_cast Nat.le_succ N
  have hsourceTail : ∀u : ℝ,0 < u→∀ᶠN : ℕ in atTop,∀j : I N,
      μ (S N j) ≤ ENNReal.ofReal ((N+1:ℝ)^(-u)) := by
    intro u hu
    filter_upwards [C.averaged_matrix_source_tail hP hγ hγone (by positivity : 0 < 2*e) hu]
      with N hN
    intro j
    have hj := hz N j
    have him := (ht N).trans_le hj.2.1
    have hre : |(z N j).re-E| ≤ C.width :=
      ((abs_le).mpr ⟨by linarith [hj.1.1],by linarith [hj.1.2]⟩).trans hwidth
    simpa only [S,abs_of_pos him,Nat.cast_add,Nat.cast_one] using
      hN (z N j) hre (by simpa only [abs_of_pos him] using hj.2.1)
        (by simpa only [abs_of_pos him] using hj.2.2)
  have hsourceGrid := polynomial_family_union_tail I S (2*(5+1)) (4*2^(2*(5+1)))
    (by positivity) hcard hsourceTail (by linarith : 0 < s+1)
  filter_upwards [hwr,hcoef,hmeshBudget,hsourceGrid,hsharp γ hγ hγone e he (s+1) (by linarith),
    eventually_ge_atTop 1] with N hwr hcoef hmeshBudget hsourceGrid hsharpN hN
  have hn : (0:ℝ)<(N+1:ℕ) := by positivity
  have hn1 : (1:ℝ)≤(N+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hm0 := R.bound_pos.le
  have hQ0 := R.inverseConstant_pos.le
  let B : Set Ω := {ω | ∃w : ℂ,|w.re-E| ≤ R.width ∧ ordinaryLowerHeight γ N ≤ w.im ∧ w.im ≤ 1 ∧
    ((N+1:ℕ):ℝ)^e/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt w.im)<
      P.entrywiseDysonError D w (fun r=>W.X (N+1) r ω)}
  have hfail : {ω | ∃w : ℂ,|w.re-E| ≤ R.width ∧ ordinaryLowerHeight γ N ≤ w.im ∧ w.im ≤ 1 ∧
      ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*w.im)<‖P.resolventMean w (fun r=>W.X (N+1) r ω)-D.M w‖} ⊆
      B∪⋃j,S N j := by
    intro ω hω
    apply Classical.byContradiction
    intro hout
    have hentry (w : ℂ) (hw : w∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1) :
        P.entrywiseDysonError D w (fun r=>W.X (N+1) r ω) ≤
        ((N+1:ℕ):ℝ)^e/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt w.im) := by
      apply le_of_not_gt
      intro hb
      exact hout (Or.inl ⟨w,(abs_le).mpr ⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,hw.2.1,hw.2.2,hb⟩)
    have hvsmall (w : ℂ) (hw : w∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1) :
        ((N+1:ℕ):ℝ)^e/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt w.im) ≤ r :=
      (squareRootScale_le_lowerHeight hn hw.2.1).trans hwr
    have hG (w : ℂ) (hw : w∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1) (i j) :
        ‖P.physicalResolvent w (fun r=>W.X (N+1) r ω) i j‖ ≤ R.bound+1 := by
      have hd := (P.entry_error_le D w (fun r=>W.X (N+1) r ω) i j).trans ((hentry w hw).trans ((hvsmall w hw).trans hr1))
      by_cases hij : i=j
      · subst j
        simp only [ite_true] at hd
        exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (R.regular _ 1 (ht N) le_rfl w hw).1 hd)
      · simp only [hij,ite_false,sub_zero] at hd
        exact hd.trans (by linarith)
    have hgrid (j : I N) : ‖P.resolventMean (z N j) (fun r=>W.X (N+1) r ω)-D.M (z N j)‖ ≤
        (2*K*(((N+1:ℕ):ℝ)^e)^2)/(((N+1:ℕ):ℝ)*(z N j).im) := by
      have hj := hz N j
      have hjpos := (ht N).trans_le hj.2.1
      have hreg := R.regular _ 1 (ht N) le_rfl (z N j) hj
      simp only [mul_one] at hreg
      let v := ((N+1:ℕ):ℝ)^e/(Real.sqrt ((N+1:ℕ):ℝ)*Real.sqrt (z N j).im)
      let a := (((N+1:ℕ):ℝ)^e)^2/(((N+1:ℕ):ℝ)*(z N j).im)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hv2 : v^2=a := squareRootScale_sq hn.le hjpos.le e
      have he2 : ((N+1:ℕ):ℝ)^(2*e)=(((N+1:ℕ):ℝ)^e)^2 := by
        simpa only [mul_comm (2:ℝ) e] using Real.rpow_mul_natCast hn.le e 2
      have hcenter : ‖blockVectorMean (fun i : Fin (N+1)=>W.centeredSchurInverse P (z N j) i ω)‖ ≤ a := by
        apply le_of_not_gt
        intro hh
        apply hout
        refine Or.inr (Set.mem_iUnion.mpr ⟨j,?_⟩)
        simpa only [S,he2,a] using hh
      have hvs : v ≤ r := hvsmall (z N j) hj
      have hsmall : (d+1:ℝ)^2*v*R.inverseConstant ≤ 1/2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvs (by positivity)) hQ0).trans hInv
      have hstableSmall : (R.bound*(d+1:ℝ)^2*R.bound*‖P.varianceCLM‖)*v ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left hvs (by positivity)).trans hStable
      have hb := W.actual_averaged_error_of_entrywise_and_centered_source P hP D (z N j) hjpos.ne' ω
        R.bound R.bound R.inverseConstant a v hm0 hm0 hQ0 ha hv (hvs.trans hr1)
        (by simpa only [v,Nat.cast_add,Nat.cast_one] using squareRootScale_sq_lower hn1 hjpos hj.2.2 he.le)
        hreg.1 hreg.2.1 hreg.2.2.1 (hentry _ hj) hsmall hstableSmall hcenter
      apply hb.trans_eq
      change K*(a+v^2)=_
      rw [hv2]
      dsimp [a]
      ring
    obtain ⟨w,hre,him,hu,hbad⟩ := hω
    have hw : w∈spectralRectangle (E-R.width) (E+R.width) (ordinaryLowerHeight γ N) 1 :=
      ⟨⟨by linarith [(abs_le.mp hre).1],by linarith [(abs_le.mp hre).2]⟩,him,hu⟩
    have hb := P.averaged_error_of_rectangle_grid hP D E R (fun r=>W.X (N+1) r ω)
      (fun r=>W.hermitian _ r ω) (ordinaryLowerHeight γ N) (R.bound+1) (2*K*(((N+1:ℕ):ℝ)^e)^2)
      (ht N) (ht1 N) (by positivity) (by positivity) (ordinaryMesh N) (hmesh N) hG hgrid w hw
    have hmesh' : (((N+1:ℕ):ℝ)*(R.bound+1)^2+R.lipschitz)*((2*R.width+1)/(ordinaryMesh N:ℝ)) ≤
        (1/2)/((N+1:ℕ):ℝ) := by
      simpa only [ordinaryMesh,Nat.cast_pow,mul_div_assoc] using hmeshBudget
    exact (not_lt_of_ge (hb.trans (averaged_scale_sum_le hn1 ((ht N).trans_le him) hu hε.le
      hcoef hmesh'))) hbad
  have hsum := (measure_union_le B (⋃j,S N j)).trans (add_le_add hsharpN
    (by simpa only [Nat.cast_add,Nat.cast_one] using hsourceGrid))
  apply (measure_mono hfail).trans (hsum.trans ?_)
  simpa only [Nat.cast_add,Nat.cast_one] using two_polynomial_tails_le (show 2 ≤ N+1 by omega) s

end WignerInput
end PolynomialWigner
