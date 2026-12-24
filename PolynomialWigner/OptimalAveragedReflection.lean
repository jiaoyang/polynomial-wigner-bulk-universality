import PolynomialWigner.OrdinaryEstimateAdapter

/-! Reflection and physical-size reindexing for optimal averaged strip laws. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

 def UpperOptimalAveragedStripLaw (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ : ℝ) : Prop :=
  ∀γ : ℝ,0 < γ→γ ≤ 1→∀ε : ℝ,0 < ε→∀s : ℝ,0 < s→∀ᶠ N : ℕ in atTop,
    μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ ((N+1:ℕ):ℝ)^(γ-1) ≤ z.im ∧ z.im ≤ 1 ∧
      ((N+1:ℕ):ℝ)^ε/(((N+1:ℕ):ℝ)*z.im) <
        ‖P.resolventMean z (fun r=>W.X (N+1) r ω)-D.M z‖} ≤
        ENNReal.ofReal (((N+1:ℕ):ℝ)^(-s))

 theorem Pencil.resolventMean_reflection (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    P.resolventMean (star z) X=(P.resolventMean z X).conjTranspose := by
  simp [Pencil.resolventMean,physicalBlockMean,Matrix.trace,
    Matrix.conjTranspose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact P.physicalResolvent_reflection X hX z i i

 theorem Pencil.resolventMean_error_reflection (P : Pencil k d) (D : DysonData P)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    ‖P.resolventMean (star z) X-D.M (star z)‖=‖P.resolventMean z X-D.M z‖ := by
  rw [P.resolventMean_reflection X hX,D.reflection,←Matrix.conjTranspose_sub,Matrix.norm_conjTranspose]

 theorem UpperOptimalAveragedStripLaw.physicalTail (h : UpperOptimalAveragedStripLaw W P D E δ)
    {γ ε s : ℝ} (hγ : 0 < γ) (hγone : γ ≤ 1) (hε : 0 < ε) (hs : 0 < s) :
    ∀ᶠN : ℕ in atTop,
      μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ z.im ∧ z.im ≤ 1 ∧
        (N:ℝ)^ε/((N:ℝ)*z.im) < ‖P.resolventMean z (fun r=>W.X N r ω)-D.M z‖} ≤
          ENNReal.ofReal ((N:ℝ)^(-s)) := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (h γ hγ hγone ε hε s hs),
    eventually_ge_atTop 1] with N hN hN1
  cases N with
  | zero => omega
  | succ N => exact hN

 theorem UpperOptimalAveragedStripLaw.signed (h : UpperOptimalAveragedStripLaw W P D E δ) :
    OptimalAveragedStripLaw W P D E δ := by
  intro γ hγ hγone ε hε s hs
  filter_upwards [h.physicalTail hγ hγone hε hs] with N hN
  apply (measure_mono ?_).trans hN
  rintro ω ⟨z,hre,him,hu,hbad⟩
  by_cases hz : 0 ≤ z.im
  · exact ⟨z,hre,by simpa only [abs_of_nonneg hz] using him,
      by simpa only [abs_of_nonneg hz] using hu,by simpa only [abs_of_nonneg hz] using hbad⟩
  · have hz' : z.im < 0 := lt_of_not_ge hz
    refine ⟨star z,?_,?_,?_,?_⟩
    · simpa using hre
    · simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using him
    · simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using hu
    · rw [P.resolventMean_error_reflection D _ (fun r=>W.hermitian _ r ω)]
      simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using hbad

end PolynomialWigner
