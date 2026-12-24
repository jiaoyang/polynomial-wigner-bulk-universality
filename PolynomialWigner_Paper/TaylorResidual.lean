import PolynomialWigner.SpectralFamilyRemainder
import PolynomialWigner_Paper.TaylorEvent

/-! Localized Taylor expansion of genuine mixed jets, summed over the
independent upper triangle and its two real coordinates. -/
noncomputable section
open MeasureTheory Filter
namespace PolynomialWigner.Paper45
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1100000

abbrev Coord (k N : ℕ) := EntryIndex k N × Bool
abbrev Config (k N : ℕ) := EntryIndex k N → ℂ
abbrev Family (k N : ℕ) := Coord k N → (ℕ × ℕ) → Config k N → ℂ

def Genuine (F : Family k N) : Prop :=
  (∀ v q, Continuous (F v q)) ∧
  ∀ v (y : OtherEntry v.1 → ℂ), ∃ J : BivariateSmoothJet, ∀ q (x : ℂ),
    J.value q x.re x.im = F v q (replaceEntry v.1 x y)

def remainder (W : WignerInput k β Ω μ) (L : ℕ) (F : Family k N) (v : Coord k N) :=
  (∫ ω, (entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
    F v (0,0) (W.entryTuple N ω) ∂μ) -
    (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
      ∫ ω, F v q (W.entryTuple N ω) ∂μ)

def major (L : ℕ) (F : Family k N) (v : Coord k N) :=
  entryJetMajorant (F v) v.1 L

theorem Genuine.nonneg {F : Family k N} (h : Genuine F) (L : ℕ) (v : Coord k N) (x : Config k N) :
    0 ≤ major L F v x := entryJetMajorant_nonneg _ (h.1 v) _ _ _

theorem Genuine.meas {F : Family k N} (h : Genuine F) (L : ℕ) (v : Coord k N) :
    Measurable (major L F v) := (continuous_entryJetMajorant _ (h.1 v) _ _).measurable

theorem Genuine.bound {F : Family k N} (h : Genuine F) (L : ℕ) (v : Coord k N) (x : Config k N)
    (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (L,L)) : ‖F v q x‖ ≤ major L F v x := by
  have he : replaceEntry v.1 (x v.1) (fun j : OtherEntry v.1 => x j) = x :=
    replaceEntry_original (fun j (_ : Unit) => x j) v.1 ()
  have hh : q ∈ cumulantRectangle (L+1,L+1) := by
    simp only [mem_cumulantRectangle] at *
    omega
  have hd := norm_derivative_le_entryJetMajorant _ (h.1 v) v.1 L q hh (x v.1)
    (fun j : OtherEntry v.1 => x j) _ _ le_rfl le_rfl
  simpa only [Complex.eta,he] using hd

variable (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]

theorem localizedResidual (L : ℕ) {F : Family k N} (hf : Genuine F)
    (v : Coord k N) (hN : 0 < N) (G : Set Ω) {C H δ : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ δ) (hg : MeasurableSet G)
    (hgood : ∀ ω ∈ G, major L F v (W.entryTuple N ω) ≤ C)
    (hbad : μ Gᶜ ≤ ENNReal.ofReal δ)
    (hm : ∀ q : ℕ, q ≤ 2*L+2 →
      Integrable (fun ω => (major L F v (W.entryTuple N ω) * ‖W.entryTuple N ω v.1‖ ^ q)^2) μ ∧
      (∫ ω, (major L F v (W.entryTuple N ω) * ‖W.entryTuple N ω v.1‖ ^ q)^2 ∂μ) ≤ H) :
    ‖remainder W L F v‖ ≤ C * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L +
        (Real.sqrt H * Real.sqrt δ) * W.entryExceptionalConstant L := by
  have hi (q : ℕ) (hq : q ≤ 2*L+2) : Integrable
      (fun ω => major L F v (W.entryTuple N ω) * ‖W.entryTuple N ω v.1‖ ^ q) μ := by
    have hz := W.measurable_entry N v.1.1 v.1.2.1.1 v.1.2.1.2
    have h0 := (hf.meas L v).comp (W.measurable_entryTuple N)
    exact ((memLp_two_iff_integrable_sq
      (h0.mul (hz.norm.pow_const q)).aestronglyMeasurable).mpr (hm q hq).1).integrable (by norm_num)
  have hdi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => F v q (W.entryTuple N ω)) μ := by
    intro q hq
    apply (hi 0 (by omega)).mono' (((hf.1 v q).measurable.comp
      (W.measurable_entryTuple N)).aestronglyMeasurable)
    filter_upwards with ω
    simpa only [pow_zero,mul_one] using hf.bound L v (W.entryTuple N ω) q hq
  have hfi : Integrable (fun ω => (entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
      F v (0,0) (W.entryTuple N ω)) μ := by
    have hx := W.complexEntryCoordinate_measurable v.2 N v.1.1 v.1.2.1.1 v.1.2.1.2
    apply (hi 1 (by omega)).mono' ((hx.mul ((hf.1 v (0,0)).measurable.comp
      (W.measurable_entryTuple N))).aestronglyMeasurable)
    filter_upwards with ω
    rw [norm_mul,pow_one,mul_comm]
    exact mul_le_mul (hf.bound L v _ _ (by simp)) (norm_entryCoordinate_le _ _) (norm_nonneg _)
      (hf.nonneg L v _)
  choose J hj using hf.2 v
  obtain ⟨R,hr,he⟩ := W.averaged_entry_cumulant_localized N hN v.1 v.2 L (F v) J (major L F v)
    G C H δ (hf.nonneg L v) hc hd (hf.meas L v) hg (fun q _ => (hf.1 v q).measurable)
    hdi hfi hj (by
      intro y x q hq s t hs ht
      rw [hj y q (⟨s,t⟩ : ℂ)]
      exact norm_derivative_le_entryJetMajorant _ (hf.1 v) _ _ _ hq _ _ _ _ hs ht)
    (fun q hq => (hm q hq).1) (fun q hq => (hm q hq).2) hgood hbad
  rw [remainder,hr,add_sub_cancel_left]
  exact he

#print axioms localizedResidual
end PolynomialWigner.Paper45
