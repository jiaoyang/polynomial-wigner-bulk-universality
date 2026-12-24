import PolynomialWigner_Paper.OverlapDiff

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {b : BoundaryData d} {V : Lifted d N} {J M ξ : ℝ}
  {x : Fin N → ℝ} {f g : Fin N → ℂ}

def farScale (N : ℕ) := (N:ℝ)^(-(2:ℝ)/5)

structure PoleBounds (x : Fin N → ℝ) (E ξ M : ℝ) (f : Fin N → ℂ) : Prop where
  point : ∀ i, ‖f i‖ ≤ M
  total : (∑ i, ‖f i‖) ≤ M*(N:ℝ)^ξ
  far : ∀ i, etaStar N < |x i-E| → ‖f i‖ ≤ M*farScale N

def winMass (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N) (i j : Fin N) :=
  if |x j-E| ≤ etaStar N ∧ |x i-E| ≤ etaStar N then overlapHSSq (dev b V i j) else 0

def linearMass (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (V : Lifted d N)
    (f : Fin N → ℂ) (i j : Fin N) := if i=j then ‖f i‖*devSize x E b V i else 0

def farMass (V : Lifted d N) (f g : Fin N → ℂ) (i j : Fin N) :=
  (‖f i‖+‖g j‖)*globalMass V i j

def farPrice {N : ℕ} (P : Pencil k d) (b : BoundaryData d) (M : ℝ) :=
  M*farScale N*(varianceCost P + ‖targetTrace P b‖)

theorem weightedDiff (P : Pencil k d) (b : BoundaryData d) (t : Bool)
    (hf : PoleBounds x E ξ M f) (hg : PoleBounds x E ξ M g)
    (hv : GlobalBounds V J) (hj : 0 < J) (hm : 0 < M) (i j : Fin N) :
    ‖(f i*g j)*discrepancy P b V t i j‖ ≤
      M^2 * varianceCost P * winMass x E b V i j +
      M * diagPrice P b J * linearMass x E b V f i j +
      farPrice (N:=N) P b M * farMass V f g i j := by
  have ht := varCostPos P
  have hd : 0 ≤ diagPrice P b J := by
    have := dimC_pos (d:=d)
    unfold diagPrice
    positivity
  have hs : 0 ≤ farScale N := by unfold farScale; positivity
  have h1 : 0 ≤ winMass x E b V i j := by unfold winMass; split; exact hsPos _; exact le_rfl
  have h2 : 0 ≤ linearMass x E b V f i j := by unfold linearMass devSize; split_ifs <;> positivity
  have h3 : 0 ≤ farPrice (N:=N) P b M * farMass V f g i j := by
    have := massPos V i j
    unfold farPrice farMass
    positivity
  rw [norm_mul,norm_mul]
  by_cases h : |x j-E| ≤ etaStar N ∧ |x i-E| ≤ etaStar N
  · apply le_add_of_le_of_nonneg _ h3
    by_cases hij : i=j
    · subst j
      apply le_add_of_nonneg_of_le (by positivity)
      simp only [discrepancy,linearMass,devSize,if_true,if_pos h.2]
      apply (mul_le_mul (mul_le_mul_of_nonneg_left (hg.point i) (norm_nonneg _))
        (diagDiff P b t hv i) (norm_nonneg _) (by positivity)).trans_eq
      ring
    apply le_add_of_le_of_nonneg _ (by positivity)
    simp only [winMass,if_pos h,discrepancy,dev,if_neg hij,zero_div,zero_smul,sub_zero]
    apply (mul_le_mul (mul_le_mul (hf.point i) (hg.point j) (norm_nonneg _) hm.le)
      (overlapEnergy P V t i j) (norm_nonneg _) (by positivity)).trans_eq
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  have hw : ‖f i‖*‖g j‖ ≤ M*farScale N*(‖f i‖+‖g j‖) := by
    by_cases a : |x j-E| ≤ etaStar N
    · exact mul_le_mul (hf.far i (lt_of_not_ge fun e => h ⟨a,e⟩))
        (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)
    rw [mul_comm ‖f i‖]
    exact mul_le_mul (hg.far j (lt_of_not_ge a)) (le_add_of_nonneg_right (norm_nonneg _))
      (norm_nonneg _) (by positivity)
  apply (mul_le_mul hw (globalDiff P b V t i j) (norm_nonneg _) (by positivity)).trans_eq
  unfold farPrice farMass
  ring

#print axioms weightedDiff
end PolynomialWigner.Paper45
