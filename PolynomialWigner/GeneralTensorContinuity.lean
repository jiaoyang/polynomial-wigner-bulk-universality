import PolynomialWigner.CompactTensorContinuity
import PolynomialWigner.GeneralTensorIntegralBound

/-! The tensor-continuity statement used after (4.58) in its full generality:
any family of locally finite real measures with continuous compact linear tests
has continuous compact tensor tests. Integer-valuedness and atomicity are absent.
-/
noncomputable section
open scoped BigOperators Topology CompactlySupported
open MeasureTheory Filter
namespace PolynomialWigner

 theorem interval_mass_le_cutoff (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (R : ℝ) :
    (ν (Set.Icc (-R) R)).toReal≤∫x,compactIntervalCutoff R x ∂ν := by
  have hi := (compactIntervalCutoff R).continuous.integrable_of_hasCompactSupport
    (μ:=ν) (compactIntervalCutoff R).hasCompactSupport
  have hn : 0≤∫x,compactIntervalCutoff R x ∂ν :=
    integral_nonneg (fun x=>(intervalCutoff_mem_Icc R x).1)
  have hb := hi.measure_le_integral
    (Eventually.of_forall (fun x=>(intervalCutoff_mem_Icc R x).1))
    (s:=Set.Icc (-R) R) (fun x hx=>le_of_eq (intervalCutoff_eq_one hx).symm)
  exact (ENNReal.toReal_le_toReal isCompact_Icc.measure_ne_top ENNReal.ofReal_ne_top).mpr hb |>.trans
    (le_of_eq (ENNReal.toReal_ofReal hn))

variable {X : Type*} [TopologicalSpace X] (μ : X→Measure ℝ)
  [∀x,IsLocallyFiniteMeasure (μ x)]
  (hμ : ∀f : ℝ→C_c ℝ,Continuous (fun x=>∫t,f t ∂μ x))
include hμ

 theorem continuous_integral_compactTensorSpan_of_linear {q : ℕ}
    {φ : C((Fin q→ℝ),ℝ)} (hφ : φ∈compactTensorSpan q) :
    Continuous (fun ξ : X=>∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ξ)) := by
  classical
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨f,rfl⟩ := hφ
    have he (ξ : X) :
        (∫y,continuousTensor (fun j=>(f j).toContinuousMap) y
          ∂Measure.pi (fun _ : Fin q=>μ ξ))=∏j,∫x,f j x ∂μ ξ := by
      have hσ : SigmaFinite (μ ξ) := inferInstance
      letI : MeasureSpace ℝ := ⟨μ ξ⟩
      letI : SigmaFinite (volume : Measure ℝ) := hσ
      exact integral_fintype_prod_eq_prod (Fin q) (fun j x=>f j x)
    simp_rw [he]
    exact continuous_finset_prod _ (fun j _=>hμ (f j))
  | zero => simpa using (continuous_const : Continuous (fun _ : X=>(0:ℝ)))
  | add φ ψ hφ hψ ihφ ihψ =>
    have hsφ := (compactTensorSpan_continuous_observable hφ).1
    have hsψ := (compactTensorSpan_continuous_observable hψ).1
    have he (ξ : X) :
        (∫y,(φ+ψ) y ∂Measure.pi (fun _ : Fin q=>μ ξ))=
          (∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ξ))+
          ∫y,ψ y ∂Measure.pi (fun _ : Fin q=>μ ξ) := by
      exact integral_add (φ.continuous.integrable_of_hasCompactSupport hsφ)
        (ψ.continuous.integrable_of_hasCompactSupport hsψ)
    simp_rw [he]
    exact ihφ.add ihψ
  | smul r φ hφ ih =>
    have he (ξ : X) :
        (∫y,(r • φ) y ∂Measure.pi (fun _ : Fin q=>μ ξ))=
          r * ∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ξ) := integral_const_mul _ _
    simp_rw [he]
    exact continuous_const.mul ih

 theorem continuous_tensorIntegral_real_fin_of_linear {q : ℕ}
    (φ : C((Fin q→ℝ),ℝ)) (hφ : HasCompactSupport φ) :
    Continuous (fun ξ : X=>∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ξ)) := by
  obtain ⟨R,hR,hs,happrox⟩ := exists_compactTensorSpan_uniform_approx φ hφ
  apply continuous_iff_continuousAt.mpr
  intro ξ
  let A : X→ℝ := fun ζ=>∫x,compactIntervalCutoff R x ∂μ ζ
  have hA : Continuous A := hμ _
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
  let F : X→ℝ := fun ζ=>∫y,ψ y ∂Measure.pi (fun _ : Fin q=>μ ζ)
  have hF : Continuous F := continuous_integral_compactTensorSpan_of_linear μ hμ hψ
  have hclose (ζ : X) (hζ : A ζ<B) :
      |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ζ))-F ζ|≤ε/4 := by
    calc
      _ ≤ δ*(μ ζ (Set.Icc (-R) R)).toReal^q :=
        abs_sub_tensorIntegral_le_mass (μ ζ) φ.continuous hφ ψ.continuous
          (compactTensorSpan_continuous_observable hψ).1 hs hψs (fun y=>by simpa only [abs_sub_comm] using herr y)
      _ ≤ δ*B^q := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ENNReal.toReal_nonneg ((interval_mass_le_cutoff (μ ζ) R).trans hζ.le) q) hδ.le
      _ = ε/4 := hδB
  have hξ := hclose ξ (by dsimp [B]; linarith)
  have hnear := (Metric.continuousAt_iff'.mp (hF.continuousAt (x:=ξ))) (ε/2) (by positivity)
  filter_upwards [hlocal,hnear] with ζ hζ hnear
  rw [Real.dist_eq] at hnear ⊢
  calc
    _ ≤ |(∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ζ))-F ζ|+
        |F ζ-F ξ|+|F ξ-(∫y,φ y ∂Measure.pi (fun _ : Fin q=>μ ξ))| :=
      (abs_sub_le _ (F ζ) _).trans (add_le_add_left (abs_sub_le (F ζ) (F ξ) _) _) |>.trans_eq (by ring)
    _ < ε := by rw [abs_sub_comm (F ξ)]; linarith [hclose ζ hζ]

/-- Arbitrary finite tensor products, independent of the choice of index type. -/
 theorem continuous_tensorIntegral_real_of_linear {ι : Type*} [Fintype ι]
    (φ : (ι→ℝ)→ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : X=>∫y,φ y ∂Measure.pi (fun _ : ι=>μ ξ)) := by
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
  have he (ξ : X) :
      (∫y,ψ y ∂Measure.pi (fun _ : Fin (Fintype.card ι)=>μ ξ))=
        ∫y,φ y ∂Measure.pi (fun _ : ι=>μ ξ) :=
    (measurePreserving_piCongrLeft (fun _ : ι=>μ ξ) e).integral_comp' φ
  exact (continuous_tensorIntegral_real_fin_of_linear μ hμ ψ hψ).congr he

/-- Complex compact tests have the same vague continuity, using their genuine
Bochner integrals and the integrability of both real components. -/
 theorem continuous_tensorIntegral_complex_of_linear {ι : Type*} [Fintype ι]
    (φ : (ι→ℝ)→ℂ) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Continuous (fun ξ : X=>∫y,φ y ∂Measure.pi (fun _ : ι=>μ ξ)) := by
  have hr := continuous_tensorIntegral_real_of_linear μ hμ (fun y=>(φ y).re)
    (Complex.continuous_re.comp hc) (hs.comp_left (by simp : (0:ℂ).re=0))
  have hi := continuous_tensorIntegral_real_of_linear μ hμ (fun y=>(φ y).im)
    (Complex.continuous_im.comp hc) (hs.comp_left (by simp : (0:ℂ).im=0))
  have he (ξ : X) :
      (∫y,φ y ∂Measure.pi (fun _ : ι=>μ ξ))=
        Complex.ofReal (∫y,(φ y).re ∂Measure.pi (fun _ : ι=>μ ξ))+
        Complex.ofReal (∫y,(φ y).im ∂Measure.pi (fun _ : ι=>μ ξ))*Complex.I := by
    have hφi : Integrable φ (Measure.pi (fun _ : ι=>μ ξ)) :=
      hc.integrable_of_hasCompactSupport hs
    apply Complex.ext
    · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
        neg_zero,add_zero,RCLike.re_to_complex] using (integral_re hφi).symm
    · simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
        zero_add,RCLike.im_to_complex] using (integral_im hφi).symm
  exact ((Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul continuous_const)).congr (fun ξ=>(he ξ).symm)


end PolynomialWigner
