import PolynomialWigner.SharpOrdinaryLocalLaw

/-! Physical-size and two-half-plane forms of the proved sharp entrywise law. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k d N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

theorem Pencil.evaluate_adjoint (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    P.evaluate (star z) X=(P.evaluate z X).conjTranspose := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hK₀ := congrArg (fun T=>T a b) P.hermitian₀
  have hK (r : Fin k) := congrArg (fun T=>T a b) (P.hermitian r)
  have hX' (r : Fin k) := congrArg (fun T=>T i j) (hX r)
  simp only [Matrix.conjTranspose_apply] at hK₀ hK hX'
  simp only [Pencil.evaluate,Pencil.constant,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.conjTranspose_apply,star_sub,star_mul,star_sum,star_star,smul_eq_mul,hK₀,hK,hX']
  by_cases hij : i=j <;> by_cases hab : a=0 ∧ b=0 <;>
    simp [distinguished,hij,Ne.symm,hab,and_comm,mul_comm]

theorem Pencil.physicalResolvent_reflection (P : Pencil k d)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (i j : Fin N) :
    P.physicalResolvent (star z) X i j=(P.physicalResolvent z X j i).conjTranspose := by
  unfold Pencil.physicalResolvent
  rw [P.evaluate_adjoint X hX,← Matrix.conjTranspose_nonsing_inv]
  rfl

theorem Pencil.entrywiseDysonError_reflection (P : Pencil k d) (D : DysonData P)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r) (z : ℂ) :
    P.entrywiseDysonError D (star z) X=P.entrywiseDysonError D z X := by
  have hle (z : ℂ) : P.entrywiseDysonError D (star z) X ≤ P.entrywiseDysonError D z X := by
    apply (P.entrywiseDysonError_le_iff D (star z) X (P.entrywiseDysonError_nonneg D z X)).mpr
    intro i j
    have hid : P.physicalResolvent (star z) X i j-(if i=j then D.M (star z) else 0)=
        (P.physicalResolvent z X j i-(if j=i then D.M z else 0)).conjTranspose := by
      rw [P.physicalResolvent_reflection X hX,D.reflection,Matrix.conjTranspose_sub]
      by_cases hij : i=j
      · subst j; simp only [ite_true]
      · simp only [hij,Ne.symm hij,ite_false,Matrix.conjTranspose_zero]
    rw [hid,Matrix.norm_conjTranspose]
    exact P.entry_error_le D z X j i
  exact le_antisymm (hle z) (by simpa only [star_star] using hle (star z))

theorem SharpOrdinaryEntrywiseLaw.physicalTail (h : SharpOrdinaryEntrywiseLaw W P D E δ)
    {γ ε s : ℝ} (hγ : 0 < γ) (hγone : γ ≤ 1) (hε : 0 < ε) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ z.im ∧ z.im ≤ 1 ∧
        (N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt z.im) <
          P.entrywiseDysonError D z (fun r=>W.X N r ω)} ≤ ENNReal.ofReal ((N:ℝ)^(-s)) := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (h γ hγ hγone ε hε s hs),
    eventually_ge_atTop 1] with N hN hN1
  cases N with
  | zero => omega
  | succ N => exact hN

theorem SharpOrdinaryEntrywiseLaw.signed_physicalTail (h : SharpOrdinaryEntrywiseLaw W P D E δ)
    {γ ε s : ℝ} (hγ : 0 < γ) (hγone : γ ≤ 1) (hε : 0 < ε) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃z : ℂ,|z.re-E| ≤ δ ∧ (N:ℝ)^(γ-1) ≤ |z.im| ∧ |z.im| ≤ 1 ∧
        (N:ℝ)^ε/(Real.sqrt (N:ℝ)*Real.sqrt |z.im|) <
          P.entrywiseDysonError D z (fun r=>W.X N r ω)} ≤ ENNReal.ofReal ((N:ℝ)^(-s)) := by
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
    · rw [P.entrywiseDysonError_reflection D _ (fun r=>W.hermitian _ r ω)]
      simpa only [Complex.star_def,Complex.conj_im,abs_of_neg hz'] using hbad

end PolynomialWigner
