import PolynomialWigner_Paper.PriorEvent
import PolynomialWigner_Paper.Chains

/-! Lemma 4.5. The conclusions for products are quantified over all other
controlled points, which includes the adjoint of every point of the strip. -/
noncomputable section
open Matrix Filter MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {k d N : ℕ} {η θ C : ℝ} {G H : Full d N}
set_option maxHeartbeats 1200000

structure PriorBounds (G : Full d N) (η C : ℝ) : Prop extends Point G η C where
  avg : ‖physicalBlockMean (N:ℂ)⁻¹ (physicalBlocks G)‖ ≤ C
  totalEnergy : entryEnergy G ≤ dimC d*C*N/η
  both : ∀ i, (∑ j, entryEnergy (physicalBlocks G i j)) +
    (∑ j, entryEnergy (physicalBlocks G j i)) ≤ 2*dimC d*C/η
  products : ∀ (H : Full d N) (θ : ℝ), Point H θ C →
    ∀ A : InternalMatrix d, ‖A‖ ≤ 1 →
    let Y := G * fullPhysicalLift A * H
    let t := min η θ
    (∀ i j, ‖physicalBlocks Y i j‖ ≤ blockConstant d*C/Real.sqrt (η*θ)) ∧
    ‖physicalBlockMean (N:ℂ)⁻¹ (physicalBlocks Y)‖ ≤ blockConstant d*C/Real.sqrt (η*θ) ∧
    blockConstant d*C/Real.sqrt (η*θ) ≤ blockConstant d*C/t ∧
    rectangularHS Y ≤ chainConstant d C * Real.sqrt ((N:ℝ)/t) / t ∧
    ∀ (F : Full d N), Point F t C → ∀ B : InternalMatrix d, ‖B‖ ≤ 1 →
      ∀ i j, ‖physicalBlocks (Y * fullPhysicalLift B * F) i j‖ ≤ blockConstant d*C^2/t^2

theorem Point.prior (g : Point G η C) : PriorBounds G η C := by
  have hc := zero_le_one.trans g.const
  have hb := blockConstant_nonneg (d:=d)
  refine ⟨g,meanBound G hc g.block,g.total,?_,?_⟩
  · intro i
    exact (add_le_add (g.rows i) (g.cols i)).trans_eq (by ring)
  intro H θ h A ha Y t
  have ht : 0 < t := lt_min g.pos h.pos
  have gg := g.lower ht (min_le_left _ _)
  have hh := h.lower ht (min_le_right _ _)
  have hblock (i j : Fin N) : ‖physicalBlocks Y i j‖ ≤ blockConstant d*C/Real.sqrt (η*θ) :=
    (g.mid h A i j).trans (mul_le_of_le_one_right (by positivity) ha)
  refine ⟨hblock,meanBound Y (by positivity) hblock,?_,?_,?_⟩
  · apply div_le_div_of_nonneg_left (by positivity) ht
    rw [Real.le_sqrt ht.le (mul_nonneg g.pos.le h.pos.le),sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) ht.le g.pos.le
  · have hn : 0 ≤ chainConstant d C := hc.trans (le_max_of_le_left (le_max_left _ _))
    apply (chainBase (.pair gg hh A)).2.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) ha) ht.le
  · intro F hf B hB i j
    apply (gg.third hh hf A B i j).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ ha (norm_nonneg _) hB)) (sq_nonneg _)

/-- One event for all points of the strip, with constants fixed before γ. -/
theorem priorBounds {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pencil k (Fintype.card κ)}
    {p : NCPolynomial k} (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E) :
    ∃ r R C : ℝ, 0 < r ∧ 0 < R ∧ 1 ≤ C ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ G : ℕ → Set Ω, HighProbability μ G ∧
      ∀ N, ∀ ω ∈ G N, 0 < N ∧ (∀ l, ‖W.X N l ω‖ ≤ R) ∧
      ∀ z : ℂ, |z.re-E| ≤ r → (N:ℝ)^(γ-1) ≤ |z.im| → |z.im| ≤ 1 →
        let T := (P.evaluate z (fun l => W.X N l ω))⁻¹
        PriorBounds T |z.im| C ∧ PriorBounds Tᴴ |z.im| C := by
  obtain ⟨r,R,L,ha,hb,hc,h⟩ := priorEvent S hp W E hr
  refine ⟨r,R,L,ha,hb,hc,?_⟩
  intro γ hg hg'
  obtain ⟨G,ht,hG⟩ := h γ hg hg'
  refine ⟨G,ht,?_⟩
  intro N ω hw
  obtain ⟨hn,hx,hz⟩ := hG N ω hw
  refine ⟨hn,hx,?_⟩
  intro z he hl hu
  have pz := hz z he hl hu
  exact ⟨pz.prior,pz.adjoint.prior⟩

#print axioms priorBounds
end PolynomialWigner.Paper45
