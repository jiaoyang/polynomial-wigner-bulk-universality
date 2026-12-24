import PolynomialWigner.WeakOrdinaryLocalLaw
import PolynomialWigner.OrdinarySingleEntries
import PolynomialWigner.OrdinaryCountBudget
import PolynomialWigner.MicroscopicTraceNormalization
import PolynomialWigner.MinimalMicroscopicDecomposition

/-! The proved weak entrywise law already yields bounded ordinary resolvent
entries and the actual all-radius particle-count budget. -/
noncomputable section
open scoped BigOperators ENNReal Topology
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
variable {k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {W : WignerInput k β Ω μ} {P : Pencil k d} {D : DysonData P} {E δ : ℝ}

def weakOrdinaryGood (W : WignerInput k β Ω μ) (P : Pencil k d)
    (D : DysonData P) (E δ γ : ℝ) (N : ℕ) : Set Ω :=
  {ω | ∀z : ℂ,|z.re-E|≤δ → (N:ℝ)^(γ-1)≤z.im → z.im≤1 →
    P.entrywiseDysonError D z (fun r=>W.X N r ω)≤(N:ℝ)^(-(γ/16))}

/-- Reindex the actual N+1-dimensional construction to the physical size N. -/
theorem WeakOrdinaryEntrywiseLaw.physicalTail (h : WeakOrdinaryEntrywiseLaw W P D E δ)
    {γ s : ℝ} (hγ : 0<γ) (hγone : γ≤1) (hs : 0<s) :
    ∀ᶠ N : ℕ in atTop,
      μ {ω | ∃z : ℂ,|z.re-E|≤δ ∧ (N:ℝ)^(γ-1)≤z.im ∧ z.im≤1 ∧
        (N:ℝ)^(-(γ/16))<P.entrywiseDysonError D z (fun r=>W.X N r ω)}≤
          ENNReal.ofReal ((N:ℝ)^(-s)) := by
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (h γ hγ hγone s hs),
    eventually_ge_atTop 1] with N hN hN1
  cases N with
  | zero => omega
  | succ N => exact hN

theorem WeakOrdinaryEntrywiseLaw.good_tail (h : WeakOrdinaryEntrywiseLaw W P D E δ)
    {γ s : ℝ} (hγ : 0<γ) (hγone : γ≤1) (hs : 0<s) :
    ∀ᶠ N : ℕ in atTop,μ (weakOrdinaryGood W P D E δ γ N)ᶜ≤ENNReal.ofReal ((N:ℝ)^(-s)) := by
  have he (N : ℕ) : (weakOrdinaryGood W P D E δ γ N)ᶜ=
      {ω | ∃z : ℂ,|z.re-E|≤δ ∧ (N:ℝ)^(γ-1)≤z.im ∧ z.im≤1 ∧
        (N:ℝ)^(-(γ/16))<P.entrywiseDysonError D z (fun r=>W.X N r ω)} := by
    ext ω
    simp only [weakOrdinaryGood,Set.mem_compl_iff,Set.mem_setOf_eq,not_forall,_root_.not_imp,not_le,exists_prop]
  simpa only [he] using h.physicalTail hγ hγone hs

theorem Pencil.physicalResolvent_norm_le_entrywise (P : Pencil k d) (D : DysonData P)
    {N : ℕ} (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖P.physicalResolvent z X i j‖≤P.entrywiseDysonError D z X+‖D.M z‖ := by
  have h := P.entry_error_le D z X i j
  by_cases hij : i=j
  · subst j
    simp only [ite_true] at h
    have ht := norm_add_le (P.physicalResolvent z X i i-D.M z) (D.M z)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add_right h _)
  · simp only [hij,ite_false,sub_zero] at h
    exact h.trans (le_add_of_nonneg_right (norm_nonneg _))

/-- Every admissible deterministic spectral sequence has a bounded genuine
inverse-entry event. This uses the weak rate only to make the error at most one. -/
def WeakOrdinaryEntrywiseLaw.singleEntryEvent (h : WeakOrdinaryEntrywiseLaw W P D E δ)
    {γ : ℝ} (hγ : 0<γ) (hγone : γ≤1) (z : ℕ → ℂ)
    (hwindow : ∀ᶠ N in atTop, |(z N).re-E|≤δ ∧ (N:ℝ)^(γ-1)≤(z N).im ∧ (z N).im≤1)
    (M : ℝ) (hM0 : 0≤M) (hM : ∀ᶠ N in atTop,‖D.M (z N)‖≤M) :
    OrdinarySingleEntryEvent W P z where
  bound := 1+M
  bound_nonneg := by linarith
  good := weakOrdinaryGood W P D E δ γ
  tail := fun _ hs=>h.good_tail hγ hγone hs
  single := by
    filter_upwards [hwindow,hM,eventually_ge_atTop 1] with N hz hMN hN
    intro ω hω
    have herror := hω (z N) hz.1 hz.2.1 hz.2.2
    have hp : (N:ℝ)^(-(γ/16))≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    rintro ⟨a,i⟩ ⟨b,j⟩
    have hentry : ‖P.physicalResolvent (z N) (fun r=>W.X N r ω) i j a b‖≤
        ‖P.physicalResolvent (z N) (fun r=>W.X N r ω) i j‖ :=
      Matrix.norm_entry_le_entrywise_sup_norm _
    exact hentry.trans ((P.physicalResolvent_norm_le_entrywise D (z N) _ i j).trans
      (add_le_add (herror.trans hp) hMN))

/-- Condition R supplies the deterministic bound in the single-entry event,
uniformly for every spectral sequence in one smaller fixed strip. -/
theorem WeakOrdinaryEntrywiseLaw.bounded_single_entry_events
    (h : WeakOrdinaryEntrywiseLaw W P D E δ) (hδ : 0<δ) (hR : ConditionR D E) :
    ∃a : ℝ,0<a ∧ ∀γ : ℝ,0<γ → γ≤1 → ∀z : ℕ → ℂ,
      (∀ᶠ N : ℕ in atTop,|(z N).re-E|≤a ∧ (N:ℝ)^(γ-1)≤(z N).im ∧ (z N).im≤1) →
      Nonempty (OrdinarySingleEntryEvent W P z) := by
  obtain ⟨w,M,hw,hM,hbound⟩ := hR
  let a := min δ (w/2)
  have ha : 0<a := lt_min hδ (half_pos hw)
  refine ⟨a,ha,?_⟩
  intro γ hγ hγone z hz
  have hwindow : ∀ᶠ N in atTop,|(z N).re-E|≤δ ∧ (N:ℝ)^(γ-1)≤(z N).im ∧ (z N).im≤1 :=
    hz.mono (fun N hN=>⟨hN.1.trans (min_le_left _ _),hN.2⟩)
  have hMean : ∀ᶠ N in atTop,‖D.M (z N)‖≤M := by
    filter_upwards [hz,eventually_ge_atTop 1] with N hN hN1
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    apply (hbound (z N) _ ((Real.rpow_pos_of_pos hn _).trans_le hN.2.1)).1
    exact lt_of_le_of_lt (hN.1.trans (min_le_right _ _)) (by linarith)
  exact ⟨h.singleEntryEvent hγ hγone z hwindow M hM.le hMean⟩

theorem Pencil.mean_error_le_entrywise_of_pos (P : Pencil k d) (D : DysonData P)
    {N : ℕ} (hN : 0<N) (z : ℂ) (X : Fin k → Matrix (Fin N) (Fin N) ℂ) :
    ‖P.resolventMean z X-D.M z‖≤P.entrywiseDysonError D z X := by
  cases N with
  | zero => omega
  | succ N => exact P.mean_error_le_entrywise D z X

/-- The imaginary part of the actual polynomial Stieltjes transform is
controlled by the distinguished block of the same realizing pencil. -/
theorem Pencil.polynomialStieltjes_im_le_entrywise (P : Pencil k d)
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (D : DysonData P) {N : ℕ} (hN : 0<N)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀r,(X r).conjTranspose=X r)
    (z : ℂ) (hz : z.im≠0) :
    (physicalStieltjes (polynomialMatrixEigenvalues p hp X hX) z).im≤
      P.entrywiseDysonError D z X+‖D.M z‖ := by
  have hid : P.resolventMean z X 0 0=physicalStieltjes (polynomialMatrixEigenvalues p hp X hX) z := by
    simpa only [Pencil.resolventMean,trace_distinguished_mul,polynomialMatrixEigenvalues] using
      P.distinguished_physical_trace p hp hP X hX z hz
  rw [←hid]
  apply (Complex.im_le_norm _).trans ((Matrix.norm_entry_le_entrywise_sup_norm _).trans ?_)
  calc
    _≤‖P.resolventMean z X-D.M z‖+‖D.M z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (P.resolventMean z X-D.M z) (D.M z)
    _≤_ := add_le_add_right (P.mean_error_le_entrywise_of_pos D hN z X) _

/-- A weak local law and Condition R supply the actual uniform scalar event
required by the all-radius counting argument. -/
theorem WeakOrdinaryEntrywiseLaw.scalar_count_event (h : WeakOrdinaryEntrywiseLaw W P D E δ)
    (hδ : 0≤δ) (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (hR : ConditionR D E) :
    ∃M : ℝ,0≤M ∧ ∀γ,0<γ → γ<1 → ∀ᶠ N : ℕ in atTop,
      ∀ω∈weakOrdinaryGood W P D E δ γ N,∀η,(N:ℝ)^(γ-1)≤η → η≤1 →
        (physicalStieltjes (polynomialMatrixEigenvalues p hp (fun r=>W.X N r ω)
          (fun r=>W.hermitian N r ω)) ((E:ℂ)+(η:ℂ)*Complex.I)).im≤M := by
  obtain ⟨w,M,hw,hM,hbound⟩ := hR
  refine ⟨1+M,by linarith,?_⟩
  intro γ hγ _
  filter_upwards [eventually_ge_atTop 1] with N hN ω hω η hlo hhi
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hη : 0<η := (Real.rpow_pos_of_pos hn _).trans_le hlo
  have hre : |(((E:ℂ)+(η:ℂ)*Complex.I):ℂ).re-E|≤δ := by simpa using hδ
  have he := hω ((E:ℂ)+(η:ℂ)*Complex.I) hre (by simpa using hlo) (by simpa using hhi)
  have hone : (N:ℝ)^(-(γ/16))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hDM := (hbound ((E:ℂ)+(η:ℂ)*Complex.I) (by simpa using hw) (by simpa using hη)).1
  exact (P.polynomialStieltjes_im_le_entrywise p hp hP D (by omega) _
    (fun r=>W.hermitian N r ω) _ (by simpa using hη.ne')).trans (add_le_add (he.trans hone) hDM)

theorem WeakOrdinaryEntrywiseLaw.particleDensityBudget_stochasticallyDominated
    (h : WeakOrdinaryEntrywiseLaw W P D E δ) (hδ : 0≤δ)
    (p : NCPolynomial k) (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (hR : ConditionR D E) :
    StochasticallyDominated μ
      (fun N ω=>particleDensityBudget (polynomialMatrixEigenvalues p hp
        (fun r=>W.X N r ω) (fun r=>W.hermitian N r ω)) E) (fun _=>1) := by
  obtain ⟨M,hM,hscalar⟩ := h.scalar_count_event hδ p hp hP hR
  exact PolynomialWigner.particleDensityBudget_stochasticallyDominated _ E 1 M (by norm_num) hM
    (weakOrdinaryGood W P D E δ)
    (fun γ hγ hγone s hs=>h.good_tail hγ hγone.le hs) hscalar

end PolynomialWigner
