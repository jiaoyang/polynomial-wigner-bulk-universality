import PolynomialWigner_Paper.StarScale
import PolynomialWigner.AdjointTraceFamily
import PolynomialWigner.RegularCoordinateExpansion

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable (W : WignerInput k β Ω μ)

def pairValue (P : Pencil k d) (N : ℕ) (z w : ℂ) (A B : InternalMatrix d) (ω : Ω) :=
  trace (mean (P.physicalTwoResolvent z w (fun i => W.X N i ω) A)*B)

theorem pairValueScale (z w : ℂ) (A B : InternalMatrix d) (a : ℂ) (ω : Ω) :
    pairValue W P N z w (a • A) (a • B) ω = a^2 * pairValue W P N z w A B ω := by
  have hl : physicalLift (n:=Fin N) (a • A) = a • physicalLift A :=
    map_smul (physicalLiftLinearMap N) a A
  simp only [pairValue,Pencil.physicalTwoResolvent,hl,Matrix.mul_smul,Matrix.smul_mul,mean,
    physicalBlockMean_smul,trace_smul,smul_eq_mul,sq,mul_assoc]

theorem pairValueAdd (z w : ℂ) (A B T : InternalMatrix d) :
    pairValue W P N z w A B =
    fun ω => trace (error W P N z w A T ω*B) + trace (T*B) := by
  funext ω
  simp only [pairValue,error,Matrix.sub_mul,trace_sub,sub_add_cancel,mean]

theorem pairValueInt [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (hn : 0 < N) (he : 1 ≤ (N:ℝ)*height z w)
    (hz : |z.im| ≤ 1) (hw : |w.im| ≤ 1) (A B : InternalMatrix (Fintype.card κ)) :
    Integrable (pairValue W P N z w A B) μ := by
  have h1 := he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have h2 := he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg N))
  have hu (u : ℂ) (hu : 1 ≤ (N:ℝ)*|u.im|) : u.im ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hu) (Nat.cast_nonneg _))
  have hm : Measurable (pairValue W P N z w A B) := by
    rw [pairValueAdd W _ _ _ _ 0]
    exact (errorMeas W (S.realizes hp) (hu z h1) (hu w h2) A 0 B).add measurable_const
  obtain ⟨C,hC,h⟩ := roughPoint S hp
  let d := Fintype.card κ
  open CutoffPolynomialBound in
  · obtain ⟨b,_,s,hs⟩ := (const (dimC d)).mul ((((const (blockConstant d)).mul hC).mul
      (const ‖A‖)).mul (const ‖B‖))
    apply scaledMono W hm.aestronglyMeasurable (b:=b) (s:=s) (N:=N)
    intro ω
    let x := W.entryTuple N ω
    have hh : ∀ i, Point (invs (input P z w x) i) 1 (C (scaledEntryEnvelope N x)) := by
      rintro (_|_)
      · exact h N hn x z h1 hz
      · exact h N hn x w h2 hw
    have H := pairMean _ A hh
    unfold x input at H
    rw [div_one,W.hermitianMatricesFromEntries_entryTuple] at H
    exact (normTraceOp _).trans ((mul_le_mul_of_nonneg_left (prodNorm H (le_refl ‖B‖))
      dimC_pos.le).trans ((le_abs_self _).trans (hs _ (scaledEntryEnvelope_one_le hn x))))

theorem pairValueMean [IsProbabilityMeasure μ] (H : TwoPoint D E r h K)
    (a : Pair E r h γ N z w) {A B : InternalMatrix d}
    (ha : Test D z.re A) (hb : Test D z.re B) {u : ℝ}
    (h : ∀ T, IsSolution D z w A T →
      ‖∫ ω, trace (error W P N z w A T ω * B) ∂μ‖ ≤ u ∧
      Integrable (fun ω => trace (error W P N z w A T ω * B)) μ) :
    ‖∫ ω, pairValue W P N z w A B ω ∂μ‖ ≤ u + dimC d*K := by
  obtain ⟨T,ht⟩ := H.solve a.band A
  obtain ⟨h1,h2⟩ := h T ht
  rw [pairValueAdd W _ _ _ _ T,integral_add h2 (integrable_const _),integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  exact (norm_add_le _ _).trans (add_le_add h1 ((normTraceOp _).trans
    (mul_le_mul_of_nonneg_left ((prodNorm (H.regularNorm a.band ha ht) hb.1).trans_eq
      (mul_one _)) dimC_pos.le)))

#print axioms pairValueInt
end PolynomialWigner.Paper45
