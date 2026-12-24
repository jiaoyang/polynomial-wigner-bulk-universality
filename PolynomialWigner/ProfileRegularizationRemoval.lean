import PolynomialWigner.PositiveRegularizedProfileDyson
import PolynomialWigner.ProfileDysonParameter

/-! A single continuous physical variance-profile branch is chosen on the
closed damping interval. Its zero-damping value is the limit of positive
solutions, with uniform O(1/N) error and a genuine bounded stability inverse. -/
noncomputable section
open scoped BigOperators Topology ComplexOrder Matrix
open Filter Set
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {k d : ℕ}

theorem Pencil.exists_profile_parameter_radius (L : Pencil k d)
    (C m : ℝ) (hC : 0≤C) (hm : 0≤m) :
    ∃r : ℝ,0<r ∧
      (2+C)*(d+1:ℝ)^2*(‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*r)≤1/2 := by
  let f : ℝ→ℝ := fun r=>(2+C)*(d+1:ℝ)^2*
    (‖L.varianceCLM‖*r*(2*m+r)+(m+r)^2*r)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlim : Tendsto f (𝓝 0) (𝓝 0) := by simpa [f] using hf.tendsto 0
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨a/2,by positivity,?_⟩
  exact (hball (by simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,
    abs_of_pos (half_pos ha)]; linarith)).le

theorem profile_imaginary_posSemidef_at_zero {N : ℕ}
    (R : ℝ→Fin (N+1)→InternalMatrix d) {u₀ : ℝ} (hu₀ : 0<u₀)
    (hR : ContinuousOn R (Icc 0 u₀))
    (hpos : ∀u∈Ioc 0 u₀,∀i,(hermitianImag (R u i)).PosDef) :
    ∀i,(hermitianImag (R 0 i)).PosSemidef := by
  let t : ℕ→ℝ := fun n=>u₀/((n+1:ℕ):ℝ)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t,div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0))
  have htm (n : ℕ) : t n∈Ioc 0 u₀ := by
    constructor
    · dsimp [t]; positivity
    · dsimp [t]; exact div_le_self hu₀.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have ht' : Tendsto t atTop (𝓝[Icc 0 u₀] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Filter.Eventually.of_forall (fun n=>⟨(htm n).1.le,(htm n).2⟩)⟩
  have hlim := (hR 0 ⟨le_rfl,hu₀.le⟩).tendsto.comp ht'
  intro i
  apply posSemidef_of_tendsto (continuous_hermitianImag.tendsto _ |>.comp
    ((continuous_apply i).tendsto _ |>.comp hlim))
  exact Filter.Eventually.of_forall (fun n=>(hpos (t n) (htm n) i).posSemidef)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Pencil k (Fintype.card ι)}

/-- The actual Wigner variance profile admits a continuous regularized
physical branch down to u=0. All constants are chosen before N,z,u. -/
theorem WignerInput.conditionR_continuous_positive_profileDyson
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] (W : WignerInput k β Ω μ)
    (S : FockSchurRealization (ι:=ι) L) (E : ℝ) (hR : ConditionR S.dysonData E) :
    ∃δ u₀ K K₀ C : ℝ,0<δ ∧ 0<u₀ ∧ 0≤K ∧ 0<K₀ ∧ 0<C ∧
      ∀ᶠN : ℕ in atTop,∃R : ℂ→ℝ→Fin (N+1)→InternalMatrix (Fintype.card ι),
      ∀z : ℂ,|z.re-E|<δ → 0<z.im →
        ContinuousOn (R z) (Icc 0 u₀) ∧ ∀u∈Icc 0 u₀,
        ‖R z u-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R z u i)).PosSemidef) ∧
        (0<u → ∀i,(hermitianImag (R z u i)).PosDef) ∧
        (∀i,(R z u i).det≠0) ∧
        (∀i,(R z u i)⁻¹=L.regularizedConstant z u-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) (R z u) i) ∧
        (∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z u) H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R z u) (Q H)=H) ∧
          (∀H,‖Q H‖≤C*‖H‖)) ∧
        ‖R z u-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
  obtain ⟨δ,u₁,K₀,C,hδ,hu₁,hK₀,hC,hbound⟩ := S.conditionR_regularizedM_bounds E hR
  obtain ⟨K₁,hK₁,hplain⟩ := W.eventually_exists_stable_profileDyson L C C hC.le hC.le
  obtain ⟨K₂,hK₂,hpositive⟩ := W.eventually_exists_positive_stable_profileDyson L C C hC.le hC.le
  let K := K₁+K₂
  have hK : 0≤K := add_nonneg hK₁ hK₂
  obtain ⟨r,hr,hsmall⟩ := L.exists_profile_parameter_radius C C hC.le hC.le
  obtain ⟨b,hb,hcor⟩ := W.actual_diagonalProfileCorrection_bound L
  let u₀ := min u₁ (r/(4*(K₀+1)))
  have hu₀ : 0<u₀ := lt_min hu₁ (by positivity)
  have hKu : K₀*u₀≤r/4 := by
    have h := min_le_right u₁ (r/(4*(K₀+1)))
    change u₀≤r/(4*(K₀+1)) at h
    have hh := (le_div_iff₀ (by positivity : 0<4*(K₀+1))).mp h
    nlinarith
  have hinv : Tendsto (fun N:ℕ=>((N+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hNsmall : ∀ᶠN:ℕ in atTop,
      K/((N+1:ℕ):ℝ)≤r/4 ∧ ((N+1:ℕ):ℝ)⁻¹*b≤r := by
    have ht₁ : Tendsto (fun N:ℕ=>K/((N+1:ℕ):ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    have ht₂ : Tendsto (fun N:ℕ=>((N+1:ℕ):ℝ)⁻¹*b) atTop (𝓝 0) := by
      simpa using hinv.mul_const b
    filter_upwards [ht₁.eventually (gt_mem_nhds (by positivity : 0<r/4)),
      ht₂.eventually (gt_mem_nhds hr)] with N h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  refine ⟨δ,u₀,K,K₀,4*(2+C),hδ,hu₀,hK,hK₀,by positivity,?_⟩
  filter_upwards [hplain,hpositive,hNsmall] with N hplain hpositive hNsmall
  have hex : ∀z : ℂ,∃R : ℝ→Fin (N+1)→InternalMatrix (Fintype.card ι),
      |z.re-E|<δ → 0<z.im →
        ContinuousOn R (Icc 0 u₀) ∧ ∀u∈Icc 0 u₀,
        ‖R u-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (∀i,(hermitianImag (R u i)).PosSemidef) ∧
        (0<u → ∀i,(hermitianImag (R u i)).PosDef) ∧
        (∀i,(R u i).det≠0) ∧
        (∀i,(R u i)⁻¹=L.regularizedConstant z u-
          L.profileVariance (W.diagonalVarianceProfile (N+1)) (R u) i) ∧
        (∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R u) H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) (R u) (Q H)=H) ∧
          (∀H,‖Q H‖≤(4*(2+C))*‖H‖)) ∧
        ‖R u-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
    intro z
    by_cases hgood : |z.re-E|<δ ∧ 0<z.im
    swap
    · exact ⟨0,fun hz hy=>False.elim (hgood ⟨hz,hy⟩)⟩
    obtain ⟨hz,hy⟩ := hgood
    have hpoint : ∀u : ℝ,∃T : Fin (N+1)→InternalMatrix (Fintype.card ι),u∈Icc 0 u₀ →
        ‖T-(fun _=>L.regularizedM z u)‖≤K/((N+1:ℕ):ℝ) ∧
        (0<u → ∀i,(hermitianImag (T i)).PosDef) ∧
        (∀i,(T i).det≠0) ∧
        (∀i,(T i)⁻¹=L.regularizedConstant z u-L.profileVariance (W.diagonalVarianceProfile (N+1)) T i) ∧
        ∃Q:(Fin (N+1)→InternalMatrix (Fintype.card ι))→ₗ[ℂ](Fin (N+1)→InternalMatrix (Fintype.card ι)),
          (∀H,Q (L.variableProfileStability (W.diagonalVarianceProfile (N+1)) T H)=H) ∧
          (∀H,L.variableProfileStability (W.diagonalVarianceProfile (N+1)) T (Q H)=H) ∧
          (∀H,‖Q H‖≤(4*(2+C))*‖H‖) := by
      intro u
      by_cases hu : u∈Icc 0 u₀
      swap
      · exact ⟨0,fun h=>False.elim (hu h)⟩
      obtain ⟨_,hM,hStable⟩ := hbound z hz hy u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
      by_cases hu0 : u=0
      · obtain ⟨T,hn,hd,he,hq⟩ := hplain (L.regularizedConstant z u) (L.regularizedM z u)
          (S.regularizedM_dyson_mul z hy u hu.1) hM hStable
        refine ⟨T,fun _=>⟨hn.trans ?_,?_,hd,he,hq⟩⟩
        · apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [K]; linarith
        · intro hp; simpa [hu0] using hp
      · have hup : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        obtain ⟨T,hn,hp,hd,he,hq⟩ := hpositive (L.regularizedConstant z u) (L.regularizedM z u)
          (S.regularizedM_dyson_mul z hy u hu.1) hM hStable
          (L.regularizedConstant_negative_imaginary_posDef hy.le hup)
          (L.regularizedM_imaginary_posDef hy.le hup)
        refine ⟨T,fun _=>⟨hn.trans ?_,fun _=>hp,hd,he,hq⟩⟩
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp [K]; linarith
    choose R hR using hpoint
    have hnear (u : ℝ) (hu : u∈Icc 0 u₀) :
        ‖R u-(fun _=>S.M z)‖≤K/((N+1:ℕ):ℝ)+K₀*u := by
      have hc : ‖(fun _ : Fin (N+1)=>L.regularizedM z u)-(fun _=>S.M z)‖≤K₀*u := by
        apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK₀.le hu.1)).mpr
        intro i
        exact (hbound z hz hy u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩).1
      calc
        _ = ‖(R u-(fun _=>L.regularizedM z u))+((fun _=>L.regularizedM z u)-(fun _=>S.M z))‖ := by
          congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hR u hu).1 hc)
    have hEq (u : ℝ) (hu : u∈Icc 0 u₀) (i : Fin (N+1)) :
        (L.regularizedConstant z u-L.profileVariance (W.diagonalVarianceProfile (N+1)) (R u) i)*R u i=1 := by
      rw [←(hR u hu).2.2.2.1 i]
      exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((hR u hu).2.2.1 i))
    have hc : ContinuousOn R (Icc 0 u₀) := by
      refine L.profile_dyson_parameter_continuousOn (Icc 0 u₀) (W.diagonalVarianceProfile (N+1))
        (S.M z) (L.regularizedConstant z) R hC.le hC.le hr.le (by positivity)
        ?_ ?_ ?_ hEq (hcor N) ?_ ?_
      · simpa only [S.regularizedM_zero z hy.ne'] using (hbound z hz hy 0 ⟨le_rfl,hu₁.le⟩).2.1
      · simpa only [S.regularizedM_zero z hy.ne'] using (hbound z hz hy 0 ⟨le_rfl,hu₁.le⟩).2.2
      · intro u hu
        have ht : K₀*u≤r/4 := (mul_le_mul_of_nonneg_left hu.2 hK₀.le).trans hKu
        exact (hnear u hu).trans (by linarith [hNsmall.1])
      · exact le_trans (by gcongr; exact hNsmall.2) hsmall
      · unfold Pencil.regularizedConstant
        fun_prop
    have hzero := profile_imaginary_posSemidef_at_zero R hu₀ hc
      (fun u hu=>(hR u ⟨hu.1.le,hu.2⟩).2.1 hu.1)
    refine ⟨R,fun _ _=>⟨hc,?_⟩⟩
    intro u hu
    obtain ⟨hn,hp,hd,he,hq⟩ := hR u hu
    refine ⟨hn,?_,hp,hd,he,hq,hnear u hu⟩
    rcases eq_or_lt_of_le hu.1 with rfl|hu'
    · exact hzero
    · exact fun i=>(hp hu' i).posSemidef
  choose R hR using hex
  exact ⟨R,hR⟩

end PolynomialWigner
