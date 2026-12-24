import PolynomialWigner_Paper.MicroGrowth

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {M : ℝ} (W : WignerInput k β Ω μ)

theorem meanExpr (h : ExprCap P M) (hz : z.im ≠ 0) (hs : |z.im| ≤ 1)
    (hl : 1/|z.im| ≤ M*N) (hn : 0 < N) (a b : Fin (d+1)) :
    MicroExpr P M 2 (fun x : Config k N =>
      P.resolventMean z (hermitianMatricesFromEntries x) a b) := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hu : ‖(N:ℂ)⁻¹‖ ≤ M := by
    rw [norm_inv,Complex.norm_natCast]
    exact (inv_le_one_of_one_le₀ hn').trans h.one
  have hc : (Fintype.card (Fin N):ℝ) ≤ M*N := by
    rw [Fintype.card_fin]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h.one
  have he := MicroExpr.sum (P:=P) (M:=M) hc (fun i : Fin N =>
    MicroExpr.entry z hz hs hl (a,i) (b,i))
  have ht := (MicroExpr.const (N:=N) (P:=P) _ hu).up (show 0 ≤ 1 by decide)
  simpa only [Pencil.resolventMean,Pencil.physicalResolvent,physicalBlockMean,trace,diag_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,physicalBlocks_apply,entryAtom,atomG] using ht.mul he

def envelopeCost (W : WignerInput k β Ω μ) (q : ℕ) :=
  ((k:ℝ)+1)^q*(1+(k:ℝ)*W.entryMomentConstant q)

theorem envelopeMoment [IsProbabilityMeasure μ] (q : ℕ) (hn : 0 < N) :
    (∫ ω, scaledEntryEnvelope N (W.entryTuple N ω)^q ∂μ) ≤
      envelopeCost W q * (N:ℝ)^(q+2*(q+1)) := by
  simp only [scaledEntryEnvelope,mul_pow,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (W.integral_entryEnvelope_pow_le N q hn)
    (pow_nonneg (Nat.cast_nonneg N) q)).trans_eq
  rw [pow_add]
  unfold envelopeCost
  ring

theorem roughMoment [IsProbabilityMeasure μ] {F : Ω → ℂ} {b : ℝ} {s : ℕ}
    (hm : Measurable F) (hb : 0 ≤ b) (hn : 0 < N)
    (h : ∀ ω, ‖F ω‖ ≤ b*scaledEntryEnvelope N (W.entryTuple N ω)^s) (q : ℕ) :
    Integrable (fun ω => ‖F ω‖^q) μ ∧
    (∫ ω, ‖F ω‖^q ∂μ) ≤ b^q*envelopeCost W (s*q)*(N:ℝ)^(s*q+2*(s*q+1)) := by
  have ht := (scaledIntegrable W N (s*q)).const_mul (b^q)
  have hu (ω) : ‖F ω‖^q ≤ b^q * scaledEntryEnvelope N (W.entryTuple N ω)^(s*q) := by
    rw [pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h ω) _
  have hi : Integrable (fun ω => ‖F ω‖^q) μ :=
    ht.mono' (hm.norm.pow_const q).aestronglyMeasurable (ae_of_all μ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hu ω)
  refine ⟨hi,(integral_mono hi ht hu).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (envelopeMoment W _ hn) (by positivity)

def JetMoments (W : WignerInput k β Ω μ) (P : Pencil k d) : Prop :=
  ∀ M : ℝ, ExprCap P M → ∀ n r q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∃ s : ℕ,
    ∀ N, 0 < N → ∀ f : Config k N → ℂ, MicroExpr P M n f →
      ∀ l : List (Coord k N), l.length = r →
      let Y := fun ω => ‖partials l f (W.entryTuple N ω)‖^q
      Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ B*(N:ℝ)^s

theorem microMoments [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p) : JetMoments W P := by
  intro M h n r q
  obtain ⟨b,hb,s,hs⟩ := microGrowth S hp h (derivedDepth n r)
  refine ⟨b^q*envelopeCost W (s*q),?_,s*q+2*(s*q+1),?_⟩
  · have := W.entryMomentConstant_nonneg (s*q)
    unfold envelopeCost
    positivity
  intro N hn f hf l hl
  have a := hf.iterated (S.realizes hp) h l
  rw [hl] at a
  exact roughMoment W (((a.cont (S.realizes hp)).measurable).comp (W.measurable_entryTuple N))
    hb hn (fun ω => hs N hn _ a _) q

#print axioms microMoments
end PolynomialWigner.Paper45
