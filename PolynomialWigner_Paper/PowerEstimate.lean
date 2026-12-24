import PolynomialWigner_Paper.PowerStep
import PolynomialWigner.ActualSecondCumulantChannel

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N d k : ℕ} {η C M : ℝ} {L : PairMatrix d N} {β : Beta} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (W : WignerInput k β Ω μ)
    (P : Pencil k d) (z : ℂ) (A B : InternalMatrix d)
set_option maxHeartbeats 1400000

def secondBudget := W.entryCumulantBudget (1,0) + W.entryCumulantBudget (0,1)
def powerCost (C M : ℝ) (l : ℕ) :=
  (k:ℝ) * 2 * (secondBudget W * l * (4 * baseCost P C M 1 ^ 2))

def powerTerm (m n : ℕ) (L : PairMatrix d N) :=
  ∑ v : Coord k N, W.entryCoordinateVariance N v * stepTerm P z A B m n L v

theorem powerScale {b D : ℝ} (hN : 0 < N) (he : 0 < η) :
    D*(N:ℝ)⁻¹ * ((2*(b * rho N η * Real.sqrt ((N:ℝ)/η))) *
      (2*(b * psi N η * Real.sqrt ((N:ℝ)/η)))) = D * (4*b^2) * psi N η ^ 2 := by
  have hn : 0 < (N:ℝ) := by positivity
  calc
    _ = D*(N:ℝ)⁻¹ * (4*b^2*rho N η*psi N η) * Real.sqrt ((N:ℝ)/η)^2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity)]
      unfold psi rho
      field_simp
      ring

theorem powerEstimate (hL : Valid L) (h : ∀ s, Point (invs L s) η C)
    (hn : 0 < N) (hN : 1 ≤ (N:ℝ)*η) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ M) (hz : ‖P.constant z‖ ≤ M)
    (m n : ℕ) :
    ‖powerTerm W P z A B m n L‖ ≤ powerCost W P C M (m+n) * psi N η ^ 2 *
      ‖fluctuation P z A B L‖^(m+n-1) := by
  let b := baseCost P C M 1
  let y := fluctuation P z A B L
  let Q := ((m+n:ℕ):ℝ)*‖y‖^(m+n-1)
  let V := secondBudget W
  have hv : 0 ≤ V := add_nonneg (W.entryCumulantBudget_nonneg _) (W.entryCumulantBudget_nonneg _)
  have hq : 0 ≤ Q := by unfold Q; positivity
  let D := V * ((m+n:ℕ):ℝ) * (4*b^2) * psi N η ^ 2 * ‖y‖^(m+n-1)
  let t := fun a (j : Upper N) s => W.entryCoordinateVariance N ((a,j),s) *
    stepTerm P z A B m n L ((a,j),s)
  have ht (a : Fin k) (s : Bool) : ∑ j, ‖t a j s‖ ≤ D := by
    let f := fun j : Upper N => entryTest A B (physicalEntryDirection P.K (a,j) s) L
    let g := fun j : Upper N => along (realDirections P a j) (fluctuation P z A B) [s] L
    obtain ⟨hf,hg⟩ := actualEnergies P z A B hL h hN ha hb hz a s
    have hu : ∀ j, ‖t a j s‖ ≤ (Q * (V * (N:ℝ)⁻¹)) * (‖f j‖ * ‖g j‖) := by
      intro j
      unfold t stepTerm
      rw [norm_mul,norm_mul]
      apply (mul_le_mul (W.entryCoordinateVariance_bound N hn _)
        (mul_le_mul_of_nonneg_left (stepNorm _ _ _ _) (norm_nonneg _))
        (by positivity) (show 0 ≤ V * (N:ℝ)⁻¹ by positivity)).trans_eq
      change V * (N:ℝ)⁻¹ * (‖f j‖ * (Q * ‖g j‖)) = _
      ring
    apply (Finset.sum_le_sum fun j _ => hu j).trans
    rw [← Finset.mul_sum,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf.pair hg)
      (by positivity)) hq).trans_eq
    rw [powerScale hn (h false).pos]
    unfold D b Q
    ring
  apply (norm_sum_le _ _).trans
  simp only [Fintype.sum_prod_type]
  apply le_trans _ (show (∑ _ : Fin k, ∑ _ : Bool, D) = _ by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
      Nat.cast_ofNat,powerCost,D,V,b,y]
    ring).le
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun s _ => ht a s

#print axioms powerEstimate
end PolynomialWigner.Paper45
