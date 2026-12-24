import PolynomialWigner_Paper.MicroWhole

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) {b : BoundaryData (Fintype.card κ)}
    (hr : PaperRegular (S.fockSchurRealization hp).dysonData E b)
set_option maxHeartbeats 1800000

def Whole {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) (P : Pencil k d)
    (E : ℝ) (b : BoundaryData d) (T : Set ℂ) (ξ M B : ℝ) (s : ℕ)
    (W : WignerInput k β Ω μ) (N : ℕ) (ω : Ω) : Prop :=
  let X := fun i => W.X N i ω
  let x := eigen hp X (W.hermitian N · ω)
  let R := scaledEntryEnvelope N (W.entryTuple N ω)
  let u := B*R^s
  (∀ i, ‖X i‖ ≤ R ∧ ∀ a b, ‖X i a b‖ ≤ R) ∧
  (∀ t, radiusCount (fun i => |x i-E|) t ≤ N) ∧
  (∀ t q : ℝ, floorHeight N ξ ≤ t → 2 ≤ q →
    (∑ i, if t < |x i-E| then 1/|x i-E|^q else 0) ≤ (N:ℝ)^(1+⌈q⌉₊)) ∧
  ∀ w ∈ T, let z := spectralParameter N E b.sigma w
    (∑ i, 1/‖(x i:ℂ)-z‖) ≤ N*(M*N) ∧
    (∀ i j, ‖P.physicalResolvent z X i j‖ ≤ u) ∧ ‖P.resolventMean z X‖ ≤ u ∧
    ‖scalar x E b w‖ ≤ scalarCost b u

include hr in
theorem microBounds (T : Set ℂ) (ht : IsCompact T) (hoff : ∀ w ∈ T, w.im ≠ 0)
    {ξ : ℝ} (hx : 0 < ξ) (hx' : ξ < 1/10) :
    JetMoments W P ∧
    (∀ q : ℕ, ∀ N, 0 < N →
      Integrable (fun ω => scaledEntryEnvelope N (W.entryTuple N ω)^q) μ ∧
      (∫ ω, scaledEntryEnvelope N (W.entryTuple N ω)^q ∂μ) ≤
        envelopeCost W q * (N:ℝ)^(q+2*(q+1))) ∧
    ∃ R C M L : ℝ, 0 < R ∧ 1 ≤ C ∧ 0 < M ∧ 0 < L ∧
    (∃ G, HighProbability μ G ∧ ∀ N, ∀ ω ∈ G N,
      Micro hp P E b T ξ R C M L (fun i => W.X N i ω) (W.hermitian N · ω)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∃ s : ℕ, ∀ᶠ N in atTop, ∀ ω, Whole hp P E b T ξ M B s W N ω := by
  obtain ⟨R,C,M,L,hR,hC,hM,hL,G,hG,h⟩ := microEvent S hp W E hr T ht hoff hx hx'
  obtain ⟨B,hb,s,hs⟩ := inverseWhole S hp W M
  refine ⟨microMoments W S hp,fun q N hn => ⟨scaledIntegrable W N q,envelopeMoment W q hn⟩,
    R,C,M,L,hR,hC,hM,hL,⟨G,hG,h⟩,B,hb,s,?_⟩
  have hn : ∀ᶠ N in atTop, (G N).Nonempty := by
    filter_upwards [hG.2 1 one_pos,eventually_gt_atTop 1] with N hN hn
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,Set.compl_empty,measure_univ] at hN
    have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
    exact (not_lt_of_ge hN) (ENNReal.ofReal_lt_one.mpr (by
      rw [Real.rpow_neg_one]
      exact inv_lt_one_of_one_lt₀ h1))
  filter_upwards [hn,eventually_gt_atTop 0] with N hN hn ω
  obtain ⟨v,hv⟩ := hN
  have he : floorHeight N ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn) (by linarith)
  refine ⟨inputWhole W hn ω,radiusCount_le_card _,fun t q hl hq => tailWhole _ hn hx hl hq,?_⟩
  intro w hw z
  have a := (h N v hv).near w hw
  obtain ⟨h1,h2⟩ := hs N hn ω z a.off (a.height.trans he) a.depth
  refine ⟨firstWhole _ a,h1,h2,?_⟩
  simpa only [mul_one] using scalarBound hp (S.realizes hp) _ (W.hermitian N · ω)
    hn a.off (le_refl (1:ℝ)) (h2.trans_eq (mul_one _).symm)

#print axioms microBounds
end PolynomialWigner.Paper45
