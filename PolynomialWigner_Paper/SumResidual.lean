import PolynomialWigner_Paper.TaylorResidual

/-! Uniformity over the observables and spectral points is obtained by
quantifying over the actual mixed jets after the size threshold. -/
noncomputable section
open Filter MeasureTheory
namespace PolynomialWigner.Paper45
variable {k N : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
set_option maxHeartbeats 1300000

def truncation (a D : ℕ) := 2*(a+D+3)
def numOrders (L : ℕ) : ℝ := (cumulantRectangle (L+1,L+1)).card

theorem majorBound (L : ℕ) (F : Family k N) (v : Coord k N) (x : Config k N) (b : ℝ)
    (h : ∀ q ∈ cumulantRectangle (L+1,L+1), ∀ t ∈ entryUnitSquare,
      ‖F v q (contractEntry v.1 x t)‖ ≤ b) : major L F v x ≤ numOrders L*b := by
  apply (entryJetMajorant_le _ _ _ _ (fun _ => b) h).trans_eq
  simp [numOrders]

theorem uniformResidual (W : WignerInput k β Ω μ) [IsProbabilityMeasure μ]
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (ht : ∀ q : ℕ, ∀ᶠ N : ℕ in atTop, μ.real (G N)ᶜ ≤ ((N:ℝ)^q)⁻¹)
    (a D s : ℕ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let L := truncation a D
    ∀ᶠ N : ℕ in atTop, ∀ F : Family k N, Genuine F →
      (∀ v, ∀ q ∈ cumulantRectangle (L+1,L+1), ∀ x : Config k N,
        ‖F v q x‖ ≤ A * ((N:ℝ)*entryNormEnvelope x)^s) →
      (∀ v, ∀ q ∈ cumulantRectangle (L+1,L+1), ∀ ω ∈ G N, ∀ t ∈ entryUnitSquare,
        ‖F v q (contractEntry v.1 (W.entryTuple N ω) t)‖ ≤ B * (N:ℝ)^a) →
      (∑ v, ‖remainder W L F v‖) ≤ ((N:ℝ)^D)⁻¹ := by
  intro L
  let J := 2*L+2
  let b := 3*s+2*J+1
  let V := numOrders L*A
  let U := numOrders L*B
  let H := V^2 * (((k:ℝ)+1)^(2*(s+J)) * (1+(k:ℝ)*W.entryMomentConstant (2*(s+J))))
  let δ := fun N => μ.real (G N)ᶜ
  let M := fun N : ℕ => H*(N:ℝ)^(2*b)
  let T := fun N : ℕ => U*(N:ℝ)^a*(Real.sqrt N)⁻¹^(L+2)*W.entryRemainderConstant L +
      Real.sqrt (M N)*Real.sqrt (δ N)*W.entryExceptionalConstant L
  have hn : 0 ≤ numOrders L := Nat.cast_nonneg _
  have hu : 0 ≤ U := mul_nonneg hn hb
  have hv : 0 ≤ V := mul_nonneg hn ha
  have hh : 0 ≤ H := by
    have := W.entryMomentConstant_nonneg (2*(s+J))
    unfold H
    positivity
  have hr := summed_localized_remainder_arbitrarily_small k a b D U H
    (W.entryRemainderConstant L) (W.entryExceptionalConstant L)
    (fun N => U*(N:ℝ)^a) M δ (fun N => (2*k*N^2:ℕ)*T N)
    hu hh (W.entryRemainderConstant_nonneg _) (W.entryExceptionalConstant_nonneg _)
    (fun N => by positivity) (fun N => by unfold M; positivity)
    (fun _ _ => le_rfl) (Eventually.of_forall fun _ => le_rfl) ht
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hr,eventually_gt_atTop 0] with N hN hpos
  intro F hf hrough hgood
  apply le_trans _ hN
  have ht' : 0 ≤ T N := by
    have := W.entryRemainderConstant_nonneg L
    have := W.entryExceptionalConstant_nonneg L
    unfold T
    positivity
  have hcount : ((Fintype.card (Coord k N)):ℝ) ≤ (2*k*N^2:ℕ) := by
    exact_mod_cast card_entryCoordinates_le k N
  apply le_trans _ (mul_le_mul_of_nonneg_right hcount ht')
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro v _
  have hpoly (x : Config k N) : major L F v x ≤ V*(N:ℝ)^s*entryNormEnvelope x^s := by
    rw [mul_assoc,← mul_pow,show V = numOrders L*A from rfl,mul_assoc]
    apply majorBound
    intro q hq t ht
    apply (hrough v q hq _).trans
    have hx := zero_le_one.trans (entryNormEnvelope_one_le (contractEntry v.1 x t))
    gcongr
    exact entryNormEnvelope_contract_le _ _ _ ht
  have hm := W.weighted_majorant_second_moments N hpos v.1 _ (hf.meas L v) (hf.nonneg L v)
    (V*(N:ℝ)^s) s J (by positivity) hpoly
  apply localizedResidual W L hf v hpos (G N) (by positivity)
    (by unfold δ; exact measureReal_nonneg) (hG N) _ (by simp [δ,measureReal_def]) _
  · intro ω hw
    rw [show U = numOrders L*B from rfl,mul_assoc]
    exact majorBound L F v _ _ (fun q hq => hgood v q hq ω hw)
  intro q hq
  refine ⟨(hm q hq).1,(hm q hq).2.trans_eq ?_⟩
  unfold M H b
  rw [mul_pow,←pow_mul,show 2*(3*s+2*J+1)=s*2+2*(2*(s+J)+1) by omega,pow_add]
  ring

#print axioms uniformResidual
end PolynomialWigner.Paper45
