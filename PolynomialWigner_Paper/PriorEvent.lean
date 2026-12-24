import PolynomialWigner_Paper.Word
import PolynomialWigner.FixedWignerOperatorNorm

noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1500000

def HighProbability (μ : Measure Ω) (G : ℕ → Set Ω) : Prop :=
  (∀ N, MeasurableSet (G N)) ∧ ∀ s : ℝ, 0 < s →
    ∀ᶠ N : ℕ in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal ((N:ℝ)^(-s))

theorem HighProbability.inter {G H : ℕ → Set Ω} (g : HighProbability μ G)
    (h : HighProbability μ H) : HighProbability μ (fun N => G N ∩ H N) := by
  refine ⟨fun N => (g.1 N).inter (h.1 N),fun s hs => ?_⟩
  filter_upwards [g.2 (s+1) (by linarith),h.2 (s+1) (by linarith),
    eventually_ge_atTop 2] with N hg hh hn
  rw [Set.compl_inter]
  exact (measure_union_le _ _).trans ((add_le_add hg hh).trans (two_polynomial_tails_le hn s))

theorem signedStripBound {P : Pencil k d} (D : DysonData P) (E : ℝ) (hr : ConditionR D E) :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∀ z : ℂ, |z.re-E| ≤ r → z.im ≠ 0 → ‖D.M z‖ ≤ L := by
  obtain ⟨δ,C,hd,hc,h⟩ := hr
  refine ⟨δ/2,1+blockConstant d*C,by positivity,by
    have := blockConstant_nonneg (d:=d)
    positivity,?_⟩
  have hu (z : ℂ) (hz : |z.re-E| ≤ δ/2) (hp : 0 < z.im) : ‖D.M z‖ ≤ 1+blockConstant d*C :=
    (opNorm_le _).trans ((mul_le_mul_of_nonneg_left (h z (by linarith) hp).1
      blockConstant_nonneg).trans (le_add_of_nonneg_left zero_le_one))
  intro z hz hn
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hi := hu (star z) (by simpa using hz) (by simpa using hneg)
    rwa [D.reflection,Matrix.l2_opNorm_conjTranspose] at hi
  exact hu z hz hpos

theorem entryScale {N : ℕ} (hn : 0 < N) {γ η : ℝ} (hl : (N:ℝ)^(γ-1) ≤ η) :
    (N:ℝ)^(γ/2) / Real.sqrt ((N:ℝ)*η) ≤ 1 := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : 0 < η := (Real.rpow_pos_of_pos h _).trans_le hl
  rw [div_le_iff₀ (by positivity),one_mul,
    show γ / 2 = γ * (1/2) by ring,Real.rpow_mul h.le,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  apply le_trans _ (mul_le_mul_of_nonneg_left hl h.le)
  rw [Real.rpow_sub h,Real.rpow_one,mul_div_cancel₀ _ h.ne']

variable [IsProbabilityMeasure μ]
theorem priorEvent {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r R C : ℝ, 0 < r ∧ 0 < R ∧ 1 ≤ C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ G : ℕ → Set Ω, HighProbability μ G ∧
      ∀ N, ∀ ω ∈ G N, 0 < N ∧ (∀ l, ‖W.X N l ω‖ ≤ R) ∧
      ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
        Point (P.evaluate z (fun l => W.X N l ω))⁻¹ |z.im| C := by
  let D := (S.fockSchurRealization hp).dysonData
  obtain ⟨a,ha,hl⟩ := oneLaw S hp W E hr
  obtain ⟨b,L,hb,hL,hu⟩ := signedStripBound D E hr
  obtain ⟨R,hR,ht⟩ := W.exists_fixed_operatorNorm_overwhelming
  obtain ⟨K,hK,hk⟩ := schurIdentities S hp R
  let M := 1 + L
  have hm : 0 < M := by unfold M; positivity
  refine ⟨min a b,R,1+M+2*(K+K^2)+(K+K*M),lt_min ha hb,hR,by nlinarith [mul_pos hK hm],?_⟩
  intro γ hg hg'
  obtain ⟨G,hG,hgG,hgood⟩ := hl γ (γ/2) hg hg' (by positivity)
  let Bad := fun N => {ω | ∃ l, R < ‖W.X N l ω‖}
  let H := fun N => if 0 < N then (toMeasurable μ (Bad N))ᶜ else ∅
  have hh : HighProbability μ H := by
    constructor
    · intro N
      unfold H
      split
      · exact (measurableSet_toMeasurable _ _).compl
      · exact MeasurableSet.empty
    · intro s hs
      filter_upwards [ht s hs,eventually_gt_atTop 0] with N hN hn
      simpa only [H,if_pos hn,compl_compl,measure_toMeasurable,Bad] using hN
  refine ⟨_,HighProbability.inter (G:=G) ⟨hG,hgG⟩ hh,?_⟩
  rintro N ω ⟨hw,hw'⟩
  have hn : 0 < N := by by_contra hn; simp [H,hn] at hw'
  have hx : ∀ l, ‖W.X N l ω‖ ≤ R := fun l => le_of_not_gt fun h =>
    (show ω ∉ toMeasurable μ (Bad N) by simpa only [H,if_pos hn,Set.mem_compl_iff] using hw')
      (subset_toMeasurable μ _ ⟨l,h⟩)
  refine ⟨hn,hx,?_⟩
  intro z hz he hs
  have hh' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hne := abs_pos.mp ((Real.rpow_pos_of_pos hh' _).trans_le he)
  letI : NeZero N := ⟨hn.ne'⟩
  have h1 := (hgood N ω hw z (le_min_iff.mp hz).1 he hs).1
  have h2 := hu z (le_min_iff.mp hz).2 hne
  apply pointOfSchur S hp _ (fun l => W.hermitian N l ω) z hK hm hne hs
    (hk N _ (fun l => W.hermitian N l ω) hx z hne)
  intro i j
  let A := P.physicalResolvent z (fun l => W.X N l ω) i j
  let B := if i=j then D.M z else 0
  apply (show ‖A‖ ≤ ‖A-B‖ + ‖B‖ by simpa using norm_add_le (A-B) B).trans
  exact add_le_add ((h1 i j).trans (entryScale hn he)) (by unfold B; split; exact h2; simpa using hL.le)

#print axioms priorEvent
end PolynomialWigner.Paper45
