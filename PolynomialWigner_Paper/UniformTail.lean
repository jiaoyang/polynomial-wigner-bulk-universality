import PolynomialWigner_Paper.ChannelBound

noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner.Paper45
variable {N k : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
set_option maxHeartbeats 950000

theorem scaledIntegrable [IsProbabilityMeasure μ] (N s : ℕ) :
    Integrable (fun ω => scaledEntryEnvelope N (W.entryTuple N ω)^s) μ := by
  simp only [scaledEntryEnvelope,mul_pow]
  exact (W.integrable_entryEnvelope_pow N s).const_mul _

theorem scaledMono [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] {F : Ω → E}
    (hf : AEStronglyMeasurable F μ) {b : ℝ} {s : ℕ}
    (h : ∀ ω, ‖F ω‖ ≤ b * scaledEntryEnvelope N (W.entryTuple N ω)^s) : Integrable F μ :=
  ((scaledIntegrable W N s).const_mul b).mono' hf (ae_of_all _ h)

theorem uniformTail [IsProbabilityMeasure μ] {G : ℕ → Set Ω} (hG : HighProbability μ G)
    {b : ℝ} (hb : 0 ≤ b) (s D : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ F : Ω → ℂ, Measurable F →
      (∀ ω, ‖F ω‖ ≤ b * scaledEntryEnvelope N (W.entryTuple N ω)^s) →
      ∀ B : Ω → ℝ, Integrable B μ → (∀ ω, 0 ≤ B ω) →
      (∀ ω ∈ G N, ‖F ω‖ ≤ B ω) →
      ‖∫ ω, F ω ∂μ‖ ≤ (∫ ω, B ω ∂μ) + ((N:ℝ)^D)⁻¹ := by
  let H := fun (N : ℕ) (x : Config k N) => ((b * scaledEntryEnvelope N x^s:ℝ) : ℂ)
  have hh (N : ℕ) (x : Config k N) : ‖H N x‖ = b * scaledEntryEnvelope N x^s := by
    have he := zero_le_one.trans (entryNormEnvelope_one_le x)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold scaledEntryEnvelope; positivity)]
  have hm (N : ℕ) : Measurable (H N) := by
    have he : Measurable (entryNormEnvelope (ι:=EntryIndex k N)) :=
      measurable_entryNormEnvelope id measurable_id
    exact Complex.measurable_ofReal.comp (measurable_const.mul ((measurable_const.mul he).pow_const s))
  have ht := W.tuple_observable_second_moment H hm b s hb (fun N _ x => (hh N x).le)
  have hc : 0 ≤ b^2*(((k : ℝ)+1)^(2*s)*(1+(k : ℝ)*W.entryMomentConstant (2*s))) := by
    have := W.entryMomentConstant_nonneg (2*s)
    positivity
  have ht' := exceptional_setIntegral_arbitrarily_small (fun N ω => H N (W.entryTuple N ω))
    G (3*s+1) D _ hc (by
      filter_upwards [eventually_gt_atTop 0] with N hn
      exact ⟨(hm N).comp (W.measurable_entryTuple N),ht N hn⟩) (by
        intro q
        filter_upwards [hG.nat q] with N hn
        simpa [measureReal_def] using ENNReal.ofReal_le_ofReal hn)
  filter_upwards [ht',eventually_gt_atTop 0] with N he hn
  intro F hf hF B hB hb' hg
  have hi := scaledMono W hf.aestronglyMeasurable hF
  apply (norm_integral_le_good_majorant_add_exceptional F B _ hi hB (hG.1 N) hb' hg).trans
  apply add_le_add le_rfl
  apply le_trans _ he
  have hh' := integrable_complex_of_integrable_norm_sq
    ((hm N).comp (W.measurable_entryTuple N)) (ht N hn).1
  exact integral_mono hi.norm.integrableOn hh'.norm.integrableOn
    (fun ω => (hF ω).trans_eq (hh N _).symm)

#print axioms uniformTail
end PolynomialWigner.Paper45
