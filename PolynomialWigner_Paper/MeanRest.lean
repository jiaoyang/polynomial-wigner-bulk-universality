import PolynomialWigner_Paper.RegularHS

noncomputable section
open Matrix MeasureTheory Filter
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable (W : WignerInput k β Ω μ)

def rest (P : Pencil k d) (N : ℕ) (z w : ℂ) (A T U B : InternalMatrix d) (ω : Ω) :=
  trace (error W P N z w A T ω * U) - Yobs W P N z w A B ω

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem errorMeas {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (A T U : InternalMatrix d) :
    Measurable (fun ω => trace (error W P N z w A T ω * U)) := by
  have hc : Continuous (input (N:=N) P z w) :=
    continuous_pi fun s => P.continuous_evaluate_hermitian (if s then w else z)
  have ht := smoothTrace (((smoothMean (smoothPairBlock (N:=N) A)).sub
    (contDiffOn_const (c:=T))).mul (contDiffOn_const (c:=U)))
  have hm := (ht.continuousOn.comp_continuous hc
    (inputValid P z w hp hz hw)).measurable.comp (W.measurable_entryTuple N)
  simp only [Function.comp_def,input,W.hermitianMatricesFromEntries_entryTuple] at hm
  exact hm
end

theorem restMeas {p : NCPolynomial k} (hp : P.Realizes p) (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (A T U B : InternalMatrix d) :
    Measurable (rest W P N z w A T U B) :=
  (errorMeas W hp hz hw A T U).sub (observableMeasurable W P hp hz hw A B)

open scoped Matrix.L2OpNorm
open CutoffPolynomialBound

theorem restRough {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p) (K M : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∃ s : ℕ, ∀ N : ℕ, 0 < N → ∀ z w : ℂ, 1 ≤ (N:ℝ)*height z w →
      |z.im| ≤ 1 → |w.im| ≤ 1 → ‖P.constant z‖ ≤ M →
      ∀ A T U B, ‖A‖ ≤ 1 → ‖T‖ ≤ K → ‖U‖ ≤ 1 → ‖B‖ ≤ M → ∀ ω,
        ‖rest W P N z w A T U B ω‖ ≤ b * scaledEntryEnvelope N (W.entryTuple N ω) ^ s := by
  obtain ⟨C,hC,h⟩ := roughPoint S hp
  let d := Fintype.card κ
  have hc := ((const (dimC d)).mul (((const (blockConstant d)).mul hC).add (const K))).add
    (rawGrowth P hC M)
  obtain ⟨b,hb,s,hs⟩ := hc
  refine ⟨b,hb,s,?_⟩
  intro N hn z w hη hz hw hc A T U B ha ht hu hb' ω
  let x := W.entryTuple N ω
  have h1 := hη.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have h2 := hη.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg N))
  have hh : ∀ i, Point (invs (input P z w x) i) 1 (C (scaledEntryEnvelope N x)) := by
    rintro (_|_)
    · exact h N hn x z h1 hz
    · exact h N hn x w h2 hw
  have hy := rawBound P z A B _ hh ha hb' hc
  rw [div_one] at hy
  have H := pairMean _ A hh
  rw [div_one] at H
  have hl := zero_le_one.trans (hh false).const
  have hd := blockConstant_nonneg (d:=d)
  have hm := H.trans (mul_le_of_le_one_right (mul_nonneg hd hl) ha)
  unfold x input at hm
  rw [W.hermitianMatricesFromEntries_entryTuple] at hm
  have he : ‖error W P N z w A T ω‖ ≤ blockConstant d*C (scaledEntryEnvelope N x)+K :=
    (norm_sub_le _ _).trans (add_le_add hm ht)
  have hu' := (prodNorm he hu).trans_eq (mul_one _)
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((normTraceOp _).trans (mul_le_mul_of_nonneg_left hu' dimC_pos.le)) hy).trans
    ((le_abs_self _).trans (hs _ (scaledEntryEnvelope_one_le hn x)))

#print axioms restRough
end PolynomialWigner.Paper45
