import PolynomialWigner.OrdinarySignedTraces

/-! The microscopic reference averaged law follows directly from the
original overwhelming ordinary averaged-error event. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Pointwise conversion from the ordinary internal operator bound to its
entrywise matrix norm, with no dimension loss. -/
theorem OrdinaryResolventEstimateEvent.averaged_entrywise
    {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P}
    {E M ρ : ℝ} {η : ℕ → ℝ}
    (O : OrdinaryResolventEstimateEvent W P D E η M ρ)
    (N : ℕ) (hN : 0<N) (ω : Ω) (hω : ω∈O.good N) (w : ℂ)
    (hw : ‖w-(E:ℂ)‖<2*η N) (hi : η N/2≤|w.im|) :
    ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹ ((P.evaluate w (fun r=>W.X N r ω))⁻¹)-D.M w‖≤
      (N:ℝ)^ρ/((N:ℝ)*|w.im|) := by
  have hh := O.averaged N hN ω hω w hw hi
  have hr : 0≤(N:ℝ)^ρ/((N:ℝ)*|w.im|) := by positivity
  apply (Matrix.norm_le_iff hr).mpr
  intro a c
  exact (matrix_entry_le_opNorm _ a c).trans hh

/-- The reference height in the microscopic matrix decomposition. -/
def averagedReferenceHeight (N : ℕ) : ℝ := if N=0 then 1 else (N:ℝ)^(-(5/6:ℝ))

theorem averagedReferenceHeight_pos (N : ℕ) : 0<averagedReferenceHeight N := by
  unfold averagedReferenceHeight
  split_ifs with h
  · norm_num
  · exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _

theorem averagedReferenceHeight_eq {N : ℕ} (hN : 0<N) :
    averagedReferenceHeight N=(N:ℝ)^(-(5/6:ℝ)) := if_neg (Nat.ne_of_gt hN)

/-- The actual reference averaged error is `≺ N⁻¹⁄⁶`; it is not an
additional local-law hypothesis in the final microscopic hierarchy. -/
theorem averaged_reference_of_ordinary_events {k d : ℕ} {β : Beta}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P) (E M : ℝ)
    (hO : ∀ρ : ℝ,0<ρ → Nonempty
      (OrdinaryResolventEstimateEvent W P D E averagedReferenceHeight M ρ)) :
    StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  refine ⟨?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  · intro ε D₀ hε _
    obtain ⟨O⟩ := hO (ε/2) (half_pos hε)
    obtain ⟨q,hq⟩ := exists_nat_gt D₀
    filter_upwards [O.tail q,eventually_ge_atTop 1] with N ht hN
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
    apply (measure_mono ?_).trans (ht.trans ?_)
    · intro ω hω
      change ω∉O.good N
      intro hg
      have he : (-(5:ℝ)/6)=-(5/6:ℝ) := by ring
      let w : ℂ := (E:ℂ)+((averagedReferenceHeight N:ℝ):ℂ)*Complex.I
      have hw : ‖w-(E:ℂ)‖<2*averagedReferenceHeight N := by
        simp only [w,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
          abs_of_pos (averagedReferenceHeight_pos N)]
        linarith [averagedReferenceHeight_pos N]
      have hi : averagedReferenceHeight N/2≤|w.im| := by
        simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
          mul_one,mul_zero,zero_mul,add_zero,zero_add,abs_of_pos (averagedReferenceHeight_pos N)]
        linarith [averagedReferenceHeight_pos N]
      have hb := O.averaged_entrywise N hN ω hg w hw hi
      have hwim : |w.im|=(N:ℝ)^(-(5/6:ℝ)) := by
        simp only [w,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
          mul_one,zero_mul,add_zero,zero_add,abs_of_pos (averagedReferenceHeight_pos N),averagedReferenceHeight_eq hN]
        exact abs_of_nonneg (Real.rpow_nonneg hn.le _)
      rw [hwim] at hb
      have hrate : (N:ℝ)^(ε/2)/((N:ℝ)*(N:ℝ)^(-(5/6:ℝ)))≤
          (N:ℝ)^ε*(N:ℝ)^(-(1:ℝ)/6) := by
        have hden : (N:ℝ)*(N:ℝ)^(-(5/6:ℝ))=(N:ℝ)^(1/6:ℝ) := by
          nth_rw 1 [←Real.rpow_one (N:ℝ)]
          rw [←Real.rpow_add hn]
          congr 1
          ring
        rw [hden,←Real.rpow_sub hn,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn1
        linarith
      have hb' := hb.trans hrate
      have hbad := hω
      simp only [Set.mem_setOf_eq,abs_of_nonneg (norm_nonneg _)] at hbad
      apply (not_lt_of_ge hb')
      simpa only [w,averagedReferenceHeight_eq hN,he] using hbad
    · apply ENNReal.ofReal_le_ofReal
      rw [←Real.rpow_natCast,←Real.rpow_neg hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

/-- A uniform ordinary averaged law also supplies the fixed reference
height. No separate reference-law premise is needed. -/
theorem averaged_reference_of_uniform_event {k d : ℕ} {β : Beta}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : WignerInput k β Ω μ) (P : Pencil k d) (D : DysonData P) (E a : ℝ) (ha : 0<a)
    (G : ℝ → ℝ → ℕ → Set Ω)
    (hG : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀q : ℝ,0<q → ∀ᶠ N in atTop,
      μ (G δ ρ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-q)))
    (hmean : ∀δ,0<δ → δ<1 → ∀ρ,0<ρ → ∀ᶠ N in atTop,∀ω∈G δ ρ N,∀η,
      (N:ℝ)^(δ-1)≤η → η≤a →
      ‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        ((P.evaluate ((E:ℂ)+(η:ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
          D.M ((E:ℂ)+(η:ℂ)*Complex.I)‖≤(N:ℝ)^ρ/((N:ℝ)*η)) :
    StochasticallyDominated μ
      (fun N ω=>‖physicalBlockMeanLinearMap (N:ℂ)⁻¹
        ((P.evaluate ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I) (fun r=>W.X N r ω))⁻¹)-
        D.M ((E:ℂ)+(((N:ℝ)^(-(5:ℝ)/6):ℝ):ℂ)*Complex.I)‖)
      (fun N=>(N:ℝ)^(-(1:ℝ)/6)) := by
  have hsmall : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(5:ℝ)/6)≤a := by
    have ht := (tendsto_rpow_neg_atTop (show (0:ℝ)<5/6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop)
    simpa only [Function.comp_def,neg_div] using ht.eventually (eventually_le_nhds ha)
  refine ⟨?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  · intro ε q hε hq
    filter_upwards [hG (1/12) (by norm_num) (by norm_num) (ε/2) (half_pos hε) q hq,
      hmean (1/12) (by norm_num) (by norm_num) (ε/2) (half_pos hε),hsmall,
      eventually_ge_atTop 1] with N ht hm hs hN
    have hn : (0:ℝ)<N := by exact_mod_cast hN
    have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
    apply (measure_mono ?_).trans ht
    intro ω hω
    change ω∉G (1/12) (ε/2) N
    intro hg
    have hb := hm ω hg ((N:ℝ)^(-(5:ℝ)/6))
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hs
    have hden : (N:ℝ)*(N:ℝ)^(-(5:ℝ)/6)=(N:ℝ)^(1/6:ℝ) := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hn]
      congr 1
      ring
    have hrate : (N:ℝ)^(ε/2)/((N:ℝ)*(N:ℝ)^(-(5:ℝ)/6))≤
        (N:ℝ)^ε*(N:ℝ)^(-(1:ℝ)/6) := by
      rw [hden,←Real.rpow_sub hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    apply (not_lt_of_ge (hb.trans hrate))
    simpa only [Set.mem_setOf_eq,abs_of_nonneg (norm_nonneg _)] using hω

end PolynomialWigner
