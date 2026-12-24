import PolynomialWigner_Paper.Word

/-! Appendix A.2. All internal factors are arbitrary matrices at the sample
point. There is no requirement that a factor be deterministic or nonzero. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {d N : ℕ} {η θ C w : ℝ} {G H F : Full d N}
set_option maxHeartbeats 1500000

theorem Point.lower (g : Point G θ C) (he : 0 < η) (hl : η ≤ θ) : Point G η C := by
  have h := div_le_div_of_nonneg_left (zero_le_one.trans g.const) he hl
  exact ⟨he,hl.trans g.small,g.const,g.block,g.operator.trans h,
    fun i => (g.row i).trans h,fun i => (g.col i).trans h⟩

theorem Point.mid (g : Point G η C) (h : Point H θ C) (B : InternalMatrix d) (i j : Fin N) :
    ‖physicalBlocks (G*fullPhysicalLift B*H) i j‖ ≤
      blockConstant d * C / Real.sqrt (η * θ) * ‖B‖ := by
  apply (g.sandwich h _ i j).trans
  exact mul_le_mul_of_nonneg_left (liftNorm _) (div_nonneg
    (mul_nonneg blockConstant_nonneg (zero_le_one.trans g.const)) (Real.sqrt_nonneg _))

theorem Point.third (g : Point G η C) (h : Point H η C) (f : Point F η C)
    (A B : InternalMatrix d) (i j : Fin N) :
    ‖physicalBlocks (G*fullPhysicalLift A*H*fullPhysicalLift B*F) i j‖ ≤
      blockConstant d * C^2 * (‖A‖*‖B‖/η^2) := by
  have he := g.pos
  have hc := zero_le_one.trans g.const
  have hb := blockConstant_nonneg (d:=d)
  rw [Matrix.mul_assoc G _ H,Matrix.mul_assoc G _ (fullPhysicalLift B)]
  apply (g.sandwich f _ i j).trans
  rw [Real.sqrt_mul_self he.le]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity :
    0 ≤ blockConstant d*C/η)).trans
  have hx : ‖fullPhysicalLift A * H‖ ≤ ‖A‖ * (C/η) :=
    (norm_mul_le _ _).trans (mul_le_mul (liftNorm _) h.operator (norm_nonneg _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hx (liftNorm _) (norm_nonneg _) (by positivity))
    (by positivity : 0 ≤ blockConstant d*C/η)).trans_eq (by ring)

inductive Chain (η C : ℝ) : Full d N → ℝ → Prop
  | single {R} (h : Point R η C) : Chain η C R 1
  | pair {R S} (g : Point R η C) (h : Point S η C) (A : InternalMatrix d) :
      Chain η C (R * fullPhysicalLift A * S) (‖A‖/η)
  | triple {R S T} (g : Point R η C) (h : Point S η C) (f : Point T η C) (A B : InternalMatrix d) :
      Chain η C (R * fullPhysicalLift A * S * fullPhysicalLift B * T) (‖A‖*‖B‖/η^2)

def chainConstant (d : ℕ) (C : ℝ) :=
  max (max C (max (blockConstant d*C) (blockConstant d*C^2)))
    (max (Real.sqrt (dimC d*C)) (max (C*Real.sqrt (dimC d*C)) (C^2*Real.sqrt (dimC d*C))))

theorem chainBase (h : Chain η C G w) :
    (∀ i j, ‖physicalBlocks G i j‖ ≤ chainConstant d C * w) ∧
    rectangularHS G ≤ chainConstant d C * Real.sqrt ((N:ℝ)/η) * w := by
  have le : C ≤ chainConstant d C := le_max_of_le_left (le_max_left _ _)
  have le₂ : blockConstant d*C ≤ chainConstant d C :=
    le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have le₃ : blockConstant d*C^2 ≤ chainConstant d C :=
    le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have ls : Real.sqrt (dimC d*C) ≤ chainConstant d C := le_max_of_le_right (le_max_left _ _)
  have ls₂ : C*Real.sqrt (dimC d*C) ≤ chainConstant d C :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have ls₃ : C^2*Real.sqrt (dimC d*C) ≤ chainConstant d C :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  cases h with
  | single g =>
    simp only [mul_one]
    exact ⟨fun i j => (g.block i j).trans le,
      g.hs.trans (mul_le_mul_of_nonneg_right ls (Real.sqrt_nonneg _))⟩
  | pair g h A =>
    have he := g.pos
    constructor
    · intro i j
      apply (g.mid h A i j).trans
      rw [Real.sqrt_mul_self he.le,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right le₂ (by positivity)
    · apply (g.pairHS h A).trans
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ls₂ (Real.sqrt_nonneg _)) (by positivity))
  | @triple R S T g h f A B =>
    have he := g.pos
    have hc := zero_le_one.trans g.const
    constructor
    · exact fun i j => (g.third h f A B i j).trans (mul_le_mul_of_nonneg_right le₃ (by positivity))
    · have hr := ((l2ActionBound_opNorm R).mono (norm_nonneg _) g.operator).mul
        (l2ActionBound_fullPhysicalLift (n:=Fin N) A _ (l2ActionBound_opNorm _))
      rw [Matrix.mul_assoc _ _ T,Matrix.mul_assoc (R*fullPhysicalLift A) S,← Matrix.mul_assoc S _ T]
      apply (rectangularHS_mul_le _ _ (by positivity) hr).trans
      apply (mul_le_mul_of_nonneg_left (h.pairHS f B) (by positivity : 0 ≤ C/η*‖A‖)).trans
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ls₃ (Real.sqrt_nonneg _)) (by positivity))

theorem blockSum (G : Full d N) :
    (∑ i, ∑ j, ‖physicalBlocks G i j‖) ≤ N * rectangularHS G := by
  let f := fun a : Fin N × Fin N => ‖physicalBlocks G a.1 a.2‖
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N × Fin N => (1:ℝ)) f
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  simp only [f,Fintype.sum_prod_type,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Nat.cast_nonneg _) (rectangularHS_nonneg _))
  rw [mul_pow,rectangularHS_sq,← physicalBlocks_entryEnergy,sq (N:ℝ)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ ‖physicalBlocks G i j‖ := norm_nonneg _
  exact (pow_le_pow_left₀ h0 (euclidean_le_hs _) 2).trans_eq (rectangularHS_sq _)

theorem chainBounds (h : Chain η C G w) :
    (∀ i j, ‖physicalBlocks G i j‖ ≤ chainConstant d C * w) ∧
    rectangularHS G ≤ chainConstant d C * Real.sqrt ((N:ℝ)/η) * w ∧
    (∑ i, ∑ j, ‖physicalBlocks G i j‖) ≤
      N * (chainConstant d C * Real.sqrt ((N:ℝ)/η) * w) :=
  ⟨(chainBase h).1,(chainBase h).2,(blockSum G).trans
    (mul_le_mul_of_nonneg_left (chainBase h).2 (Nat.cast_nonneg _))⟩

#print axioms chainBounds
end PolynomialWigner.Paper45
