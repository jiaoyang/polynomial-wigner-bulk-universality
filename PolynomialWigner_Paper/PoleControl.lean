import PolynomialWigner_Paper.FormEstimate

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {J L M R ξ : ℝ} {T : Set ℂ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : Q.PolynomialSchurRealization p) {hp : SelfAdjointPolynomial p}
    {X : Fin k → Matrix (Fin N) (Fin N) ℂ} {hX : ∀ i, (X i)ᴴ = X i}
    {b : BoundaryData (Fintype.card κ)}

def poleCost (b : BoundaryData d) (M C ξ : ℝ) :=
  (1+M/b.sigma)*(2+M+sumCost (2*C+1) M ξ+Real.sqrt (wardCost b M C))

theorem poleCostPos (b : BoundaryData d) (hm : 0 < M) (hc : 1 ≤ C) (hx : 0 < ξ) :
    0 < poleCost b M C ξ := by
  have := sumPos hc hm hx
  have := sigmaPos b
  unfold poleCost
  positivity

theorem farPole {a : ℝ} (hn : 0 < N) (hd : ‖z-(E:ℂ)‖ ≤ etaStar N/2)
    (hf : etaStar N < |a-E|) :
    (N:ℝ)⁻¹ * (1/‖(a:ℂ)-z‖) ≤ 2*farScale N := by
  have hp := starPos hn
  have h := half_distance_le_spectral_denominator a E z (by linarith)
  apply (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (half_pos hp)
    (show etaStar N/2 ≤ ‖(a:ℂ)-z‖ by linarith)) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq
  have hr : 0 < (N:ℝ) := by positivity
  have he : farScale N = (N:ℝ)⁻¹ / etaStar N := by
    rw [etaStar,←Real.rpow_neg_one,←Real.rpow_sub hr]
    unfold farScale
    norm_num
  rw [he]
  ring

theorem poleNorm (x : Fin N → ℝ) (z : ℂ) (i : Fin N) :
    ‖pole x z i‖ = (N:ℝ)⁻¹ * (1/‖(x i:ℂ)-z‖) := by
  simp [pole,invGap]

theorem PoleBounds.dominate {x : Fin N → ℝ} {f g : Fin N → ℂ} {A : ℝ}
    (h : PoleBounds x E ξ M f) (ha : 0 ≤ A) (hg : ∀ i, ‖g i‖ ≤ A*‖f i‖) :
    PoleBounds x E ξ (A*M) g := by
  refine ⟨fun i => (hg i).trans (mul_le_mul_of_nonneg_left (h.point i) ha),?_,?_⟩
  · apply (Finset.sum_le_sum fun i _ => hg i).trans
    rw [← Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.total ha
  intro i hi
  rw [mul_assoc]
  exact (hg i).trans (mul_le_mul_of_nonneg_left (h.far i hi) ha)

omit [DecidableEq κ] in
theorem Micro.poles (a : Micro hp Q E b T ξ R C M L X hX) (hc : 1 ≤ C) (hm : 0 < M)
    (hx : 0 < ξ) (hx' : ξ < 1/10) (hh : refHeight N ≤ etaStar N/2) (hw : w ∈ T) :
    let x := eigen hp X hX
    let z := spectralParameter N E b.sigma w
    let A := poleCost b M C ξ
    PoleBounds x E ξ A (pole x z) ∧ PoleBounds x E ξ A (secondPole x z b.sigma) ∧
    (∑ i, ‖pole x z i‖^2) ≤ A^2*(N:ℝ)^ξ := by
  intro x z A
  have hn := a.pos
  have hr : 0 < (N:ℝ) := by positivity
  have hs := sigmaPos b
  have ht := sumPos hc hm hx
  have hu := Real.sqrt_nonneg (wardCost b M C)
  let B := 2+M+sumCost (2*C+1) M ξ+Real.sqrt (wardCost b M C)
  have hb : 0 ≤ B := by unfold B; positivity
  have hd : B ≤ A := le_mul_of_one_le_left hb (le_add_of_nonneg_right (by positivity))
  have he (i : Fin N) : ‖pole x z i‖ ≤ M := by
    rw [poleNorm]
    exact (mul_le_mul_of_nonneg_left ((denominator _ (a.near w hw).off).2.trans (a.near w hw).depth)
      (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq (by field_simp)
  have h : PoleBounds x E ξ B (pole x z) := by
    refine ⟨fun i => (he i).trans (by unfold B; linarith),?_,?_⟩
    · simp only [poleNorm,←Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (a.first w hw) (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans
      rw [Real.rpow_add hr,Real.rpow_one]
      apply le_trans _ (mul_le_mul_of_nonneg_right (show sumCost (2*C+1) M ξ ≤ B by
        unfold B; linarith) (by positivity : 0 ≤ (N:ℝ)^ξ))
      exact le_of_eq (by field_simp; ring)
    intro i hi
    rw [poleNorm]
    exact (farPole hn ((a.displacement hx' hw).trans hh) hi).trans
      (mul_le_mul_of_nonneg_right (by unfold B; linarith) (by unfold farScale; positivity))
  refine ⟨h.dominate (by positivity) (fun i => le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (by positivity))), h.dominate (by positivity) ?_,?_⟩
  · intro i
    rw [secondPole,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
      sq,mul_div_right_comm,add_mul]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (he i) hs.le)
      (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  have hwc : 0 ≤ wardCost b M C := mul_nonneg (mul_nonneg hm.le hs.le) (scalarCostPos b hm hc)
  have ha : wardCost b M C ≤ A^2 := by
    have h' : Real.sqrt (wardCost b M C) ≤ B := le_add_of_nonneg_left (by positivity)
    simpa only [Real.sq_sqrt hwc] using pow_le_pow_left₀ hu (h'.trans hd) 2
  simp only [poleNorm,mul_pow,one_pow,div_pow,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (a.squareSum hm hw) (sq_nonneg (N:ℝ)⁻¹)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (N:ℝ)^ξ))
  exact le_of_eq (by field_simp; ring)

#print axioms Micro.poles
end PolynomialWigner.Paper45
