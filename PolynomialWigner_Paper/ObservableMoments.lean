import PolynomialWigner_Paper.UniformTail

noncomputable section
open MeasureTheory Matrix
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
set_option maxHeartbeats 1050000

def Yobs (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (ω : Ω) :=
  fluctuation P z A B (input P z w (W.entryTuple N ω))

def moment (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (m : ℕ) :=
  ∫ ω, ‖Yobs W P N z w A B ω‖^m ∂μ

def nonlinear (L : ℕ) (F : Family k N) :=
  ∑ v : Coord k N, ∑ q ∈ cumulantNonlinearOrders L,
    W.entryCumulantCoefficient N v.1 v.2 q * ∫ ω, F v q (W.entryTuple N ω) ∂μ

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem observableMeasurable (P : Pencil k d) {p : NCPolynomial k} (hp : P.Realizes p)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) (A B : InternalMatrix d) :
    Measurable (Yobs W P N z w A B) := by
  have hc : Continuous (input (N:=N) P z w) :=
    continuous_pi fun s => P.continuous_evaluate_hermitian (if s then w else z)
  exact ((realY P z A B).continuousOn.comp_continuous hc
    (inputValid P z w hp hz hw)).measurable.comp (W.measurable_entryTuple N)
end

open scoped Matrix.L2OpNorm
variable [IsProbabilityMeasure μ]

theorem observablePowers {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    {M : ℝ} {z w : ℂ} (hn : 0 < N) (he : 1 ≤ (N:ℝ)*height z w)
    (hz : |z.im| ≤ 1) (hw : |w.im| ≤ 1) (hc : ‖P.constant z‖ ≤ M)
    {A B : InternalMatrix (Fintype.card κ)} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (m : ℕ) :
    Integrable (fun ω => ‖Yobs W P N z w A B ω‖^m) μ := by
  obtain ⟨C,hC,h⟩ := roughPoint S hp
  obtain ⟨b,hb',s,hs⟩ := rawGrowth P hC M
  have h1 := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have h2 := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg N))
  have hu (u : ℂ) (hu : 1 ≤ (N:ℝ)*|u.im|) : u.im ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hu) (Nat.cast_nonneg _))
  have hm := observableMeasurable (N:=N) W P (S.realizes hp) (hu z h1) (hu w h2) A B
  apply scaledMono W (hm.norm.pow_const m).aestronglyMeasurable (b:=b^m) (s:=s*m) (N:=N)
  intro ω
  let x := W.entryTuple N ω
  have hh : ∀ i, Point (invs (input P z w x) i) 1 (C (scaledEntryEnvelope N x)) := by
    rintro (_|_)
    · exact h N hn x z h1 hz
    · exact h N hn x w h2 hw
  have ht := rawBound P z A B _ hh ha hb hc
  rw [div_one] at ht
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ht.trans ((le_abs_self _).trans
    (hs _ (scaledEntryEnvelope_one_le hn x)))) _

theorem channelIntegral (L : ℕ) {F : Family k N} (h : Genuine F) {b : ℝ} {s : ℕ}
    (hf : ∀ v, ∀ q ∈ cumulantRectangle (L,L), ∀ x,
      ‖F v q x‖ ≤ b * scaledEntryEnvelope N x ^ s) :
    (∫ ω, channel W L F (W.entryTuple N ω) ∂μ) = nonlinear W L F := by
  have hi (v : Coord k N) (q : ℕ × ℕ) (hq : q ∈ cumulantNonlinearOrders L) :
      Integrable (fun ω => W.entryCumulantCoefficient N v.1 v.2 q * F v q (W.entryTuple N ω)) μ :=
    (scaledMono W (((h.1 v q).measurable.comp (W.measurable_entryTuple N)).aestronglyMeasurable)
      (fun ω => hf v q (nonlinearData hq).1 (W.entryTuple N ω))).const_mul _
  unfold channel nonlinear
  rw [integral_finset_sum _ (fun v _ => integrable_finset_sum _ (hi v))]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_finset_sum _ (hi v)]
  exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _

#print axioms observablePowers
#print axioms channelIntegral
end PolynomialWigner.Paper45
