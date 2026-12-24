import PolynomialWigner_Paper.Channel
import PolynomialWigner_Paper.TestGrowth

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1200000

theorem channelPoint (P : Pencil k d) (z w : ℂ) (A B : InternalMatrix d)
    (m n L : ℕ) (x : Config k N) (hN : 0 < N) (hv : Valid (input P z w x))
    (h : ∀ i, Point (invs (input P z w x) i) η C) (hη : 1 ≤ (N:ℝ)*η)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M) :
    ‖channel W L (tests P z w A B m n) x‖ ≤
      channelCost W L * productCost P C M L m n * gainRate N η *
        max ‖fluctuation P z A B (input P z w x)‖ (psi N η) ^ (m+n) := by
  let b := productCost P C M L m n * rho N η *
    max ‖fluctuation P z A B (input P z w x)‖ (psi N η) ^ (m+n)
  apply le_trans _ (show channelCost W L * (b/Real.sqrt η) = _ by unfold b gainRate; ring).le
  apply channelLe _ _ _ _ hN
  intro q hq a s
  have ht := nonlinearData hq
  have hu := (siteProduct P z A B hv h hη ha hb hz L m n a s).bound (orders q)
    (by rw [ordersLength]; exact ht.2.1)
  have hh := hu.cumulant (by rw [ordersLength]; exact ht.2.2) hN (h false).pos (h false).small
  rw [ordersLength] at hh
  exact hh

theorem continuousChannel (L : ℕ) {F : Family k N} (h : Genuine F) : Continuous (channel W L F) :=
  continuous_finset_sum _ fun v _ => continuous_finset_sum _ fun q _ =>
    continuous_const.mul (h.1 v q)

theorem channelRough (L : ℕ) (F : Family k N) (x : Config k N) (hn : 0 < N)
    {b : ℝ} (hb : 0 ≤ b) {s : ℕ}
    (hf : ∀ v, ∀ q ∈ cumulantRectangle (L,L), ‖F v q x‖ ≤ b * scaledEntryEnvelope N x ^ s) :
    ‖channel W L F x‖ ≤ channelCost W L * b * scaledEntryEnvelope N x ^ (2+s) := by
  rw [pow_add]
  let R := scaledEntryEnvelope N x
  have hr : 1 ≤ R := scaledEntryEnvelope_one_le hn x
  have hh : 0 ≤ b * R^s := by positivity
  apply le_trans _ (show channelCost W L * (R^2 * (b*R^s)) = _ by unfold R; ring).le
  apply channelLe _ _ _ _ hn
  intro q hq a t
  apply le_trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (pow_le_one₀ (inverse_sqrt_entry_scale N hn).1 (inverse_sqrt_entry_scale N hn).2))
  apply (Finset.sum_le_sum fun j _ => hf ((a,j),t) q (nonlinearData hq).1).trans
  apply (upperLe (N:=N) (fun _ _ => b * R^s) (fun _ _ => hh)).trans
  simp only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (natCast_le_scaledEntryEnvelope x) _) hh

#print axioms channelPoint
#print axioms channelRough
end PolynomialWigner.Paper45
