import PolynomialWigner.FactorialTopology
import PolynomialWigner.LocalMeasureDetermination

/-! Separated compact tensor tests determine a finite measure on the open
configuration space of distinct coordinates. -/
noncomputable section
open scoped BigOperators Topology ENNReal CompactlySupported
open MeasureTheory Filter Set
namespace PolynomialWigner

lemma exists_compact_cutoff_in_open_pi {q : ℕ} {K U : Set (Fin q→ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U) :
    ∃f : C_c((Fin q→ℝ),ℝ),tsupport f⊆U ∧ EqOn f 1 K ∧ ∀x,0≤f x ∧ f x≤1 := by
  obtain ⟨C,hC,hCc,hKC,hCU⟩ := exists_compact_closed_between hK hU hKU
  have hcl : IsCompact (closure (interior C)) := hC.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hCc)
  obtain ⟨f,hf,hfone,hfrange⟩ := exists_tsupport_one_of_isOpen_isClosed
    isOpen_interior hcl hK.isClosed hKC
  have hfs : tsupport f⊆C := hf.trans interior_subset
  exact ⟨⟨f,hC.of_isClosed_subset (isClosed_tsupport f) hfs⟩,hfs.trans hCU,hfone,hfrange⟩

lemma restrict_eq_of_local_test_integrals_pi {q : ℕ} (μ ν : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set (Fin q→ℝ)} (hU : IsOpen U)
    (h : ∀f : C_c((Fin q→ℝ),ℝ),tsupport f⊆U → (∫x,f x ∂μ)=∫x,f x ∂ν) :
    μ.restrict U=ν.restrict U := by
  have hle (μ ν : Measure (Fin q→ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (h : ∀f : C_c((Fin q→ℝ),ℝ),tsupport f⊆U → (∫x,f x ∂μ)=∫x,f x ∂ν)
      (K : Set (Fin q→ℝ)) (hK : IsCompact K) (hKU : K⊆U) : μ K≤ν K := by
    rw [K.measure_eq_iInf_isOpen ν]
    refine le_iInf (fun V=>le_iInf (fun hKV=>le_iInf (fun hV=>?_)))
    obtain ⟨f,hf,hfone,hfrange⟩ := exists_compact_cutoff_in_open_pi hK
      (hV.inter hU) (subset_inter hKV hKU)
    have hfi : Integrable (fun x=>f x) μ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    calc
      μ K≤ENNReal.ofReal (∫x,f x ∂μ) := hfi.measure_le_integral
        (Eventually.of_forall (fun x=>(hfrange x).1)) (fun x hx=>(hfone hx).ge)
      _ = ENNReal.ofReal (∫x,f x ∂ν) := congrArg ENNReal.ofReal (h f (hf.trans inter_subset_right))
      _ ≤ν V := integral_le_measure (fun x _=>(hfrange x).2) (fun x hx=>by
        have hz : f x=0 := Classical.byContradiction (fun hh=>hx (hf (subset_tsupport f hh)).1)
        exact hz.le)
  have heq (K : Set (Fin q→ℝ)) (hK : IsCompact K) (hKU : K⊆U) : μ K=ν K :=
    le_antisymm (hle μ ν h K hK hKU) (hle ν μ (fun f hf=>(h f hf).symm) K hK hKU)
  apply Measure.ext
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    (hA.inter hU.measurableSet).measure_eq_iSup_isCompact μ,
    (hA.inter hU.measurableSet).measure_eq_iSup_isCompact ν]
  apply iSup_congr
  intro K
  apply iSup_congr
  intro hKA
  apply iSup_congr
  intro hK
  exact heq K hK (hKA.trans inter_subset_right)

lemma cutoff_tensor_span_integrals_eq {q : ℕ} (μ ν : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (U : Fin q→Set ℝ)
    (h : ∀f : Fin q→ℝ →C_c ℝ,(∀j,tsupport (f j)⊆U j) →
      (∫x,∏j,f j (x j) ∂μ)=∫x,∏j,f j (x j) ∂ν)
    (χ : Fin q→ℝ →C_c ℝ) (hχ : ∀j,tsupport (χ j)⊆U j)
    {ψ : C((Fin q→ℝ),ℝ)} (hψ : ψ∈continuousTensorSpan q) :
    (∫x,(continuousTensor (fun j=>(χ j).toContinuousMap)*ψ) x ∂μ) =
      ∫x,(continuousTensor (fun j=>(χ j).toContinuousMap)*ψ) x ∂ν := by
  have hi (ζ : C((Fin q→ℝ),ℝ)) (m : Measure (Fin q→ℝ)) [IsFiniteMeasure m] :
      Integrable (fun x=>(continuousTensor (fun j=>(χ j).toContinuousMap)*ζ) x) m :=
    (ContinuousMap.continuous _).integrable_of_hasCompactSupport
      (continuousTensor_hasCompactSupport χ |>.mul_right)
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨fs,rfl⟩ := hψ
    let g : Fin q→ℝ →C_c ℝ := fun j=>⟨(χ j).toContinuousMap*fs j,(χ j).hasCompactSupport.mul_right⟩
    have hg (j) : tsupport (g j)⊆U j := tsupport_mul_subset_left.trans (hχ j)
    simpa only [continuousTensor_mul,continuousTensor_apply,ContinuousMap.mul_apply,
      g,CompactlySupportedContinuousMap.coe_mk] using h g hg
  | zero => simp
  | add f g hf hg ihf ihg =>
    simp only [mul_add,ContinuousMap.add_apply,integral_add (hi f μ) (hi g μ),
      integral_add (hi f ν) (hi g ν),ihf,ihg]
  | smul r f hf ih =>
    simp only [mul_smul_comm,ContinuousMap.smul_apply,integral_smul,ih]

lemma integral_eq_of_local_tensor_integrals {q : ℕ} (μ ν : Measure (Fin q→ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (U : Fin q→Set ℝ) (hU : ∀j,IsOpen (U j))
    (h : ∀f : Fin q→ℝ →C_c ℝ,(∀j,tsupport (f j)⊆U j) →
      (∫x,∏j,f j (x j) ∂μ)=∫x,∏j,f j (x j) ∂ν)
    (φ : C_c((Fin q→ℝ),ℝ)) (hφ : tsupport φ⊆Set.pi Set.univ U) :
    (∫x,φ x ∂μ)=∫x,φ x ∂ν := by
  classical
  have hproj (j : Fin q) : (fun x : Fin q→ℝ=>x j) '' tsupport φ⊆U j := by
    rintro _ ⟨x,hx,rfl⟩
    exact hφ hx j (Set.mem_univ j)
  choose χ hχ hχone hχrange using fun j=>exists_compact_cutoff_in_open
    (φ.hasCompactSupport.image (continuous_apply j)) (hU j) (hproj j)
  let cutoff := continuousTensor (fun j=>(χ j).toContinuousMap)
  have hcut (x : Fin q→ℝ) : cutoff x*φ x=φ x := by
    by_cases hx : φ x=0
    · simp [hx]
    · have hone (j : Fin q) : χ j (x j)=1 := hχone j ⟨x,subset_tsupport φ hx,rfl⟩
      simp [cutoff,hone]
  have hcutnorm (x : Fin q→ℝ) : |cutoff x|≤1 := by
    dsimp [cutoff,continuousTensor]
    rw [abs_of_nonneg (Finset.prod_nonneg (fun j _=>(hχrange j (x j)).1))]
    exact Finset.prod_le_one (fun j _=>(hχrange j (x j)).1) (fun j _=>(hχrange j (x j)).2)
  let K := Set.pi Set.univ (fun j=>tsupport (χ j))
  have hK : IsCompact K := isCompact_univ_pi (fun j=>(χ j).hasCompactSupport)
  have hiφ (m : Measure (Fin q→ℝ)) [IsFiniteMeasure m] : Integrable (fun x=>φ x) m :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hb (ε : ℝ) (hε : 0<ε) : |(∫x,φ x ∂μ)-(∫x,φ x ∂ν)|≤ε*(μ.real Set.univ+ν.real Set.univ) := by
    obtain ⟨ψ,hψ,hap⟩ := exists_continuousTensorSpan_approx φ.toContinuousMap hK hε
    let g : C((Fin q→ℝ),ℝ) := cutoff*ψ
    have hgi (m : Measure (Fin q→ℝ)) [IsFiniteMeasure m] : Integrable (fun x=>g x) m :=
      g.continuous.integrable_of_hasCompactSupport (continuousTensor_hasCompactSupport χ |>.mul_right)
    have heq : (∫x,g x ∂μ)=(∫x,g x ∂ν) := cutoff_tensor_span_integrals_eq μ ν U h χ hχ hψ
    have hgb (x : Fin q→ℝ) : |g x-φ x|≤ε := by
      by_cases hx : x∈K
      · calc
          _ = |cutoff x*(ψ x-φ x)| := by congr 1; simp only [g,ContinuousMap.mul_apply,mul_sub,hcut]
          _ = |cutoff x| *|ψ x-φ x| := abs_mul _ _
          _ ≤1*|ψ x-φ x| := mul_le_mul_of_nonneg_right (hcutnorm x) (abs_nonneg _)
          _ ≤ε := by simpa only [one_mul] using (hap x hx).le
      · have hnot : ¬∀j,x j∈tsupport (χ j) := by simpa only [K,Set.mem_univ_pi] using hx
        obtain ⟨j,hj⟩ := not_forall.mp hnot
        have hz : χ j (x j)=0 := Classical.byContradiction (fun hh=>hj (subset_tsupport (χ j) hh))
        have hc : cutoff x=0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
        have hφz : φ x=0 := by simpa only [hc,zero_mul] using (hcut x).symm
        simp [g,hc,hφz,hε.le]
    have hbm (m : Measure (Fin q→ℝ)) [IsFiniteMeasure m] :
        |(∫x,g x ∂m)-(∫x,φ x ∂m)|≤ε*m.real Set.univ := by
      rw [←integral_sub (hgi m) (hiφ m)]
      exact norm_integral_le_of_norm_le_const (μ:=m) (f:=fun x=>g x-φ x)
        (Eventually.of_forall hgb)
    have htriangle := abs_sub_le ((∫x,φ x ∂μ)) ((∫x,g x ∂μ)) ((∫x,φ x ∂ν))
    rw [heq] at htriangle
    have hbmμ := hbm μ
    rw [heq,abs_sub_comm] at hbmμ
    nlinarith [hbm ν]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra hn
  have hp : 0 < |(∫x,φ x ∂μ)-(∫x,φ x ∂ν)| := lt_of_not_ge hn
  let M := μ.real Set.univ+ν.real Set.univ
  have hM : 0≤M := add_nonneg (measureReal_nonneg) (measureReal_nonneg)
  have hh := hb (|(∫x,φ x ∂μ)-(∫x,φ x ∂ν)|/(2*(M+1))) (by positivity)
  have he : |(∫x,φ x ∂μ)-(∫x,φ x ∂ν)|/(2*(M+1))*(2*(M+1)) =
      |(∫x,φ x ∂μ)-(∫x,φ x ∂ν)| := div_mul_cancel₀ _ (by positivity)
  dsimp only [M] at hh he hM
  nlinarith

lemma exists_injective_open_box {q : ℕ} (x : Fin q→ℝ) (hx : Function.Injective x) :
    ∃U : Fin q→Set ℝ,(∀j,IsOpen (U j)) ∧ x∈Set.pi Set.univ U ∧
      ∀y∈Set.pi Set.univ U,Function.Injective y := by
  classical
  obtain ⟨V,hV,hd⟩ := (Set.finite_range x).t2_separation
  refine ⟨fun j=>V (x j),fun j=>(hV (x j)).2,fun j _=>(hV (x j)).1,?_⟩
  intro y hy i j hij
  by_contra hne
  have hdis := hd (Set.mem_range_self i) (Set.mem_range_self j) (hx.ne hne)
  exact Set.disjoint_left.mp hdis (hy i (Set.mem_univ i)) (hij ▸hy j (Set.mem_univ j))

theorem isOpen_injective_coordinates (q : ℕ) : IsOpen {x : Fin q→ℝ|Function.Injective x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U,hU,hxU,hsub⟩ := exists_injective_open_box x hx
  exact Filter.mem_of_superset ((isOpen_set_pi Set.finite_univ (fun j _=>hU j)).mem_nhds hxU) hsub

/-- Local compact tensor equality gives equality of finite joint measures on
all configurations of distinct coordinates. -/
theorem restrict_injective_eq_of_separated_tensor_integrals {q : ℕ}
    (μ ν : Measure (Fin q→ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀f : Fin q→ℝ →C_c ℝ,
      (∀x : Fin q→ℝ,(∀j,x j∈tsupport (f j)) → Function.Injective x) →
      (∫x,∏j,f j (x j) ∂μ)=∫x,∏j,f j (x j) ∂ν) :
    μ.restrict {x|Function.Injective x}=ν.restrict {x|Function.Injective x} := by
  have hloc : ∀x : Fin q→ℝ,Function.Injective x →
      ∃V : Set (Fin q→ℝ),V∈nhds x ∧ μ.restrict V=ν.restrict V := by
    intro x hx
    obtain ⟨U,hU,hxU,hsub⟩ := exists_injective_open_box x hx
    have hopen := isOpen_set_pi Set.finite_univ (fun j _=>hU j)
    refine ⟨Set.pi Set.univ U,hopen.mem_nhds hxU,?_⟩
    apply restrict_eq_of_local_test_integrals_pi μ ν hopen
    intro φ hφ
    apply integral_eq_of_local_tensor_integrals μ ν U hU _ φ hφ
    intro f hf
    apply h f
    intro y hy
    exact hsub y (fun j _=>hf j (hy j))
  choose V hV hEq using hloc
  have hL : IsLindelof {x : Fin q→ℝ|Function.Injective x} := IsLindelof.of_coe
  obtain ⟨S,hS,hcover⟩ := hL.elim_nhds_subcover' V hV
  apply Measure.restrict_congr_mono hcover
  exact (Measure.restrict_biUnion_congr hS).mpr (fun x _=>hEq x x.property)

end PolynomialWigner
