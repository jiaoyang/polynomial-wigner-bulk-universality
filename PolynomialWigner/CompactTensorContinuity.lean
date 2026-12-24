import PolynomialWigner.MultiplicityFactorialFormula
import Mathlib.MeasureTheory.Integral.Pi

/-! Genuine vague continuity of arbitrary compact tensor tests. The proof uses
Stone–Weierstrass approximation and a continuous compact cutoff to bound all
nearby masses; there is no global bound or simplicity assumption. -/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

 theorem continuous_integral_compactTensorSpan {q : ℕ}
    {φ : C((Fin q→ℝ),ℝ)} (hφ : φ∈compactTensorSpan q) :
    Continuous (fun ξ : LocalCountingMeasure=>∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure)) := by
  classical
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨f,rfl⟩ := hφ
    have he (ξ : LocalCountingMeasure) :
        (∫y,continuousTensor (fun j=>(f j).toContinuousMap) y
          ∂Measure.pi (fun _ : Fin q=>ξ.measure))=∏j,∫x,f j x ∂ξ.measure := by
      have hσ : SigmaFinite ξ.measure := inferInstance
      letI : MeasureSpace ℝ := ⟨ξ.measure⟩
      letI : SigmaFinite (volume : Measure ℝ) := hσ
      exact integral_fintype_prod_eq_prod (Fin q) (fun j x=>f j x)
    simp_rw [he]
    exact continuous_finset_prod _ (fun j _=>continuous_linearStatistic (f j))
  | zero => simpa using (continuous_const : Continuous (fun _ : LocalCountingMeasure=>(0:ℝ)))
  | add φ ψ hφ hψ ihφ ihψ =>
    have hsφ := (compactTensorSpan_continuous_observable hφ).1
    have hsψ := (compactTensorSpan_continuous_observable hψ).1
    have he (ξ : LocalCountingMeasure) :
        (∫y,(φ+ψ) y ∂Measure.pi (fun _ : Fin q=>ξ.measure))=
          (∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure))+
          ∫y,ψ y ∂Measure.pi (fun _ : Fin q=>ξ.measure) := by
      exact integral_add (φ.continuous.integrable_of_hasCompactSupport hsφ)
        (ψ.continuous.integrable_of_hasCompactSupport hsψ)
    simp_rw [he]
    exact ihφ.add ihψ
  | smul r φ hφ ih =>
    have he (ξ : LocalCountingMeasure) :
        (∫y,(r • φ) y ∂Measure.pi (fun _ : Fin q=>ξ.measure))=
          r * ∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure) := integral_const_mul _ _
    simp_rw [he]
    exact continuous_const.mul ih

 theorem abs_sub_tensorIntegral_le_count {q : ℕ}
    (ξ : LocalCountingMeasure) {φ ψ : (Fin q→ℝ)→ℝ} {R ε : ℝ}
    (hφ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→φ y=0)
    (hψ : ∀y,(¬∀j,y j∈Set.Icc (-R) R)→ψ y=0)
    (hb : ∀y,|φ y-ψ y|≤ε) :
    |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure))-
      ∫y,ψ y ∂Measure.pi (fun _ : Fin q=>ξ.measure)|≤
        ε*(ξ.measure (Set.Icc (-R) R)).toReal^q := by
  classical
  let l := ξ.compactParticleList (isCompact_Icc (a:= -R) (b:=R))
  rw [integral_pi_restrict_of_box_support ξ.measure _ measurableSet_Icc φ hφ,
    integral_pi_restrict_of_box_support ξ.measure _ measurableSet_Icc ψ hψ,
    l.integral_pi_eq_sum,l.integral_pi_eq_sum,←Finset.sum_sub_distrib]
  calc
    |∑a : Fin q→Fin l.count, (φ (fun j=>l.position (a j))-ψ (fun j=>l.position (a j)))|
        ≤ ∑a : Fin q→Fin l.count, |φ (fun j=>l.position (a j))-ψ (fun j=>l.position (a j))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_a : Fin q→Fin l.count, ε := Finset.sum_le_sum (fun _ _=>hb _)
    _ = ε*(ξ.measure (Set.Icc (-R) R)).toReal^q := by
      rw [l.mass_eq_count]
      simp [Fintype.card_fun,mul_comm]

 theorem interval_count_le_cutoff (ξ : LocalCountingMeasure) (R : ℝ) :
    (ξ.measure (Set.Icc (-R) R)).toReal≤∫x,compactIntervalCutoff R x ∂ξ.measure := by
  have hi := (compactIntervalCutoff R).continuous.integrable_of_hasCompactSupport
    (μ:=ξ.measure) (compactIntervalCutoff R).hasCompactSupport
  have hn : 0≤∫x,compactIntervalCutoff R x ∂ξ.measure :=
    integral_nonneg (fun x=>(intervalCutoff_mem_Icc R x).1)
  have hb := hi.measure_le_integral
    (Eventually.of_forall (fun x=>(intervalCutoff_mem_Icc R x).1))
    (s:=Set.Icc (-R) R) (fun x hx=>le_of_eq (intervalCutoff_eq_one hx).symm)
  exact (ENNReal.toReal_le_toReal isCompact_Icc.measure_ne_top ENNReal.ofReal_ne_top).mpr hb |>.trans
    (le_of_eq (ENNReal.toReal_ofReal hn))

 theorem continuous_tensorIntegral_real_fin {q : ℕ}
    (φ : C((Fin q→ℝ),ℝ)) (hφ : HasCompactSupport φ) :
    Continuous (fun ξ : LocalCountingMeasure=>∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure)) := by
  obtain ⟨R,hR,hs,happrox⟩ := exists_compactTensorSpan_uniform_approx φ hφ
  apply continuous_iff_continuousAt.mpr
  intro ξ
  let A : LocalCountingMeasure→ℝ := fun ζ=>∫x,compactIntervalCutoff R x ∂ζ.measure
  have hA : Continuous A := continuous_linearStatistic _
  let B := A ξ+1
  have hA0 : 0≤A ξ := integral_nonneg (fun x=>(intervalCutoff_mem_Icc R x).1)
  have hB : 0<B := by dsimp [B]; linarith
  have hlocal : ∀ᶠζ in 𝓝 ξ,A ζ<B := hA.continuousAt (gt_mem_nhds (by dsimp [B]; linarith))
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let δ := ε/(4*B^q)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδB : δ*B^q=ε/4 := by dsimp [δ]; field_simp; ring
  obtain ⟨ψ,hψ,herr,hψs⟩ := happrox δ hδ
  let F : LocalCountingMeasure→ℝ := fun ζ=>∫y,ψ y ∂Measure.pi (fun _ : Fin q=>ζ.measure)
  have hF : Continuous F := continuous_integral_compactTensorSpan hψ
  have hclose (ζ : LocalCountingMeasure) (hζ : A ζ<B) :
      |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>ζ.measure))-F ζ|≤ε/4 := by
    calc
      _ ≤ δ*(ζ.measure (Set.Icc (-R) R)).toReal^q :=
        abs_sub_tensorIntegral_le_count ζ hs hψs (fun y=>by simpa only [abs_sub_comm] using herr y)
      _ ≤ δ*B^q := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ENNReal.toReal_nonneg ((interval_count_le_cutoff ζ R).trans hζ.le) q) hδ.le
      _ = ε/4 := hδB
  have hξ := hclose ξ (by dsimp [B]; linarith)
  have hnear := (Metric.continuousAt_iff'.mp (hF.continuousAt (x:=ξ))) (ε/2) (by positivity)
  filter_upwards [hlocal,hnear] with ζ hζ hnear
  rw [Real.dist_eq] at hnear ⊢
  calc
    _ ≤ |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>ζ.measure))-F ζ|+
        |F ζ-F ξ|+|F ξ-(∫y,φ y ∂Measure.pi (fun _ : Fin q=>ξ.measure))| :=
      (abs_sub_le _ (F ζ) _).trans (add_le_add_left (abs_sub_le (F ζ) (F ξ) _) _) |>.trans_eq (by ring)
    _ < ε := by rw [abs_sub_comm (F ξ)]; linarith [hclose ζ hζ]

/-- Arbitrary finite tensor products, independent of the choice of index type. -/
 theorem continuous_tensorIntegral_real {ι : Type*} [Fintype ι]
    (φ : (ι→ℝ)→ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : LocalCountingMeasure=>∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure)) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let h := Homeomorph.piCongrLeft (Y:=fun _ : ι=>ℝ) e
  let ψ : C((Fin (Fintype.card ι)→ℝ),ℝ) := ⟨fun y=>φ (h y),hc.comp h.continuous⟩
  have hψ : HasCompactSupport ψ := by
    apply (hs.image h.symm.continuous).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal
    · intro y hy
      exact ⟨h y,subset_tsupport φ hy,h.symm_apply_apply y⟩
    · exact (hs.image h.symm.continuous).isClosed
  have he (ξ : LocalCountingMeasure) :
      (∫y,ψ y ∂Measure.pi (fun _ : Fin (Fintype.card ι)=>ξ.measure))=
        ∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure) :=
    (measurePreserving_piCongrLeft (fun _ : ι=>ξ.measure) e).integral_comp' φ
  exact (continuous_tensorIntegral_real_fin ψ hψ).congr he

/-- Complex compact tests have the same vague continuity, using their genuine
Bochner integrals and the integrability of both real components. -/
 theorem continuous_tensorIntegral_complex {ι : Type*} [Fintype ι]
    (φ : (ι→ℝ)→ℂ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : LocalCountingMeasure=>∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure)) := by
  have hr := continuous_tensorIntegral_real (fun y=>(φ y).re)
    (Complex.continuous_re.comp hc) (hs.comp_left (by simp : (0:ℂ).re=0))
  have hi := continuous_tensorIntegral_real (fun y=>(φ y).im)
    (Complex.continuous_im.comp hc) (hs.comp_left (by simp : (0:ℂ).im=0))
  have he (ξ : LocalCountingMeasure) :
      (∫y,φ y ∂Measure.pi (fun _ : ι=>ξ.measure))=
        Complex.ofReal (∫y,(φ y).re ∂Measure.pi (fun _ : ι=>ξ.measure))+
        Complex.ofReal (∫y,(φ y).im ∂Measure.pi (fun _ : ι=>ξ.measure))*Complex.I := by
    have hφi : Integrable φ (Measure.pi (fun _ : ι=>ξ.measure)) :=
      hc.integrable_of_hasCompactSupport hs
    apply Complex.ext
    · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
        neg_zero,add_zero,RCLike.re_to_complex] using (integral_re hφi).symm
    · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
        zero_add,RCLike.im_to_complex] using (integral_im hφi).symm
  exact ((Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)).congr (fun ξ=>(he ξ).symm)

 theorem FactorialPartition.continuous_tensorIntegral_real {q : ℕ}
    (p : FactorialPartition q) (φ : (Fin q→ℝ)→ℝ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ=>p.tensorIntegral ξ φ) :=
  PolynomialWigner.continuous_tensorIntegral_real _ (hc.comp p.continuous_diagonal)
    (p.diagonal_hasCompactSupport φ hs)

 theorem FactorialPartition.continuous_tensorIntegral_complex {q : ℕ}
    (p : FactorialPartition q) (φ : (Fin q→ℝ)→ℂ)
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ=>p.tensorIntegral ξ φ) :=
  PolynomialWigner.continuous_tensorIntegral_complex _ (hc.comp p.continuous_diagonal)
    (p.diagonal_hasCompactSupport φ hs)

/-- Formula (4.58) gives continuity on all counting measures, retaining
falling multiplicities when several particle labels share one location. -/
 theorem continuous_multiplicityFactorialIntegral_real {q : ℕ}
    (φ : (Fin q→ℝ)→ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ=>multiplicityFactorialIntegral ξ φ hs) := by
  classical
  simp_rw [multiplicityFactorialIntegral_partition]
  exact continuous_finset_sum _ (fun p _=>continuous_const.mul
    (p.continuous_tensorIntegral_real φ hc hs))

 theorem continuous_multiplicityFactorialIntegral_complex {q : ℕ}
    (φ : (Fin q→ℝ)→ℂ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ=>multiplicityFactorialIntegral ξ φ hs) := by
  classical
  simp_rw [multiplicityFactorialIntegral_partition]
  exact continuous_finset_sum _ (fun p _=>continuous_const.mul
    (p.continuous_tensorIntegral_complex φ hc hs))

/-- Location-injective integration agrees with the continuous label-factorial
observable on the simple subspace. No continuity at nonsimple measures of the
location-injective expression is asserted. -/
 theorem continuousOn_factorialIntegral_simple {q : ℕ}
    (φ : (Fin q→ℝ)→ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ContinuousOn (factorialIntegral φ) {ξ : LocalCountingMeasure | ∀x,ξ.measure {x}≤1} := by
  apply (continuous_multiplicityFactorialIntegral_real φ hc hs).continuousOn.congr
  intro ξ hξ
  exact (multiplicityFactorialIntegral_eq_simple ξ hξ φ hs).symm

 theorem continuousOn_complexFactorialIntegral_simple {q : ℕ}
    (φ : (Fin q→ℝ)→ℂ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ContinuousOn (complexFactorialIntegral φ) {ξ : LocalCountingMeasure | ∀x,ξ.measure {x}≤1} := by
  apply (continuous_multiplicityFactorialIntegral_complex φ hc hs).continuousOn.congr
  intro ξ hξ
  exact (multiplicityFactorialIntegral_eq_simple ξ hξ φ hs).symm

/-- Every compact continuous test has the same observable representation as
separated tensors, now on the whole locally finite counting-measure space. -/
 theorem hasContinuousFactorialObservable_of_compactSupport {q : ℕ}
    (φ : C((Fin q→ℝ),ℝ)) (hs : HasCompactSupport φ) :
    HasContinuousFactorialObservable φ := by
  refine ⟨fun ξ=>multiplicityFactorialIntegral ξ φ hs,
    continuous_multiplicityFactorialIntegral_real φ φ.continuous hs,?_,?_⟩
  · intro N x ξ hξ
    exact multiplicityFactorialIntegral_eq_factorialStatistic ξ x hξ φ hs
  · intro ξ hξ
    exact multiplicityFactorialIntegral_eq_simple ξ hξ φ hs

end PolynomialWigner
