import PolynomialWigner_Paper.MicroDescent

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Pencil k d} {D : DysonData P} {E r h K γ C : ℝ} {z w : ℂ}
set_option maxHeartbeats 1500000

variable {b : BoundaryData d}

def scalar (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (w : ℂ) :=
  microscopicResolvent (rescaledParticles x E b.sigma) b.center w

theorem sigmaPos (b : BoundaryData d) : 0 < b.sigma := b.sigma_pos

theorem scalarEq (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (w : ℂ) (hn : 0 < N) :
    scalar x E b w =
      (physicalStieltjes x (spectralParameter N E b.sigma w) - ((b.U 0 0).re:ℂ))/(b.sigma:ℂ) :=
  microscopic_normalization x E b.sigma (b.U 0 0).re w hn.ne' (sigmaPos b).ne'

theorem scalarEntry {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (hz : (spectralParameter N E b.sigma w).im ≠ 0) :
    scalar (eigen hp X hX) E b w =
      (P.resolventMean (spectralParameter N E b.sigma w) X 0 0 -
       ((b.U 0 0).re:ℂ))/(b.sigma:ℂ) := by
  have he := P.distinguished_physical_trace p hp hP X hX _ hz
  rw [trace_distinguished_mul] at he
  rw [scalarEq _ _ _ _ hn,eigen,← he]
  rfl

def scalarCost (b : BoundaryData d) (L : ℝ) := (L + |(b.U 0 0).re|)/b.sigma

theorem scalarBound {p : NCPolynomial k} (hp : SelfAdjointPolynomial p) (hP : P.Realizes p)
    (X : Fin k → Matrix (Fin N) (Fin N) ℂ) (hX : ∀ i, (X i)ᴴ = X i)
    (hn : 0 < N) (hz : (spectralParameter N E b.sigma w).im ≠ 0) {x L : ℝ} (hx : 1 ≤ x)
    (hm : ‖P.resolventMean (spectralParameter N E b.sigma w) X‖ ≤ L*x) :
    ‖scalar (eigen hp X hX) E b w‖ ≤ scalarCost b L*x := by
  rw [scalarEntry hp hP X hX hn hz,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sigmaPos b),scalarCost,div_mul_eq_mul_div,add_mul]
  apply div_le_div_of_nonneg_right _ (sigmaPos b).le
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((entry_op _ 0 0).trans hm) (le_mul_of_one_le_right (abs_nonneg _) hx)

theorem sumSquares (x : Fin N → ℝ) (z : ℂ) (hn : 0 < N) (hz : z.im ≠ 0) :
    ∑ i, 1/‖(x i:ℂ)-z‖^2 = (N:ℝ)*(physicalStieltjes x z).im / z.im := by
  have h : 0 < (N:ℝ) := by positivity
  have hi : physicalStieltjes x z = ((N:ℝ)⁻¹:ℝ) • (∑ i, ((x i:ℂ)-z)⁻¹) := by
    simp [physicalStieltjes,Complex.real_smul]
  rw [hi,Complex.smul_im,smul_eq_mul, mul_inv_cancel_left₀ h.ne',Complex.im_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.inv_im,Complex.sub_im,Complex.ofReal_im,zero_sub,neg_neg,Complex.normSq_eq_norm_sq,
    div_right_comm,div_self hz]

theorem microWard (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (w : ℂ) (hn : 0 < N)
    (hw : w.im ≠ 0) :
    let z := spectralParameter N E b.sigma w
    (∑ i, 1/‖(x i:ℂ)-z‖^2) = (N:ℝ)^2*b.sigma^2*(scalar x E b w).im / w.im := by
  have hs := sigmaPos b
  have ht : (spectralParameter N E b.sigma w).im ≠ 0 := by
    rw [spectralParameter_im]
    exact div_ne_zero hw (by positivity)
  dsimp only
  rw [sumSquares x _ hn ht,spectralParameter_im,scalarEq _ _ _ _ hn,Complex.div_ofReal_im,
    Complex.sub_im,Complex.ofReal_im,sub_zero]
  field_simp
  ring

theorem microWardBound (x : Fin N → ℝ) (E : ℝ) (b : BoundaryData d) (w : ℂ)
    (hn : 0 < N) {M ξ : ℝ} (a : Near E M ξ N (spectralParameter N E b.sigma w)) :
    let z := spectralParameter N E b.sigma w
    (∑ i, 1/‖(x i:ℂ)-z‖^2) ≤ M*b.sigma*(N:ℝ)^2*‖scalar x E b w‖ := by
  intro z
  have hs := sigmaPos b
  have he : (physicalStieltjes x z).im = b.sigma*(scalar x E b w).im := by
    rw [scalarEq _ _ _ _ hn,Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero,
      mul_div_cancel₀ _ hs.ne']
  rw [sumSquares _ _ hn a.off,he]
  apply (le_abs_self _).trans
  rw [abs_div,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (Nat.cast_nonneg _)]
  have ht := (abs_pos.mpr a.off)
  have hh : 0 ≤ M*N := (by positivity : 0 ≤ 1/|(spectralParameter N E b.sigma w).im|).trans a.depth
  rw [div_eq_mul_one_div]
  apply (mul_le_mul_of_nonneg_left a.depth (by positivity)).trans
  apply le_trans _ (le_of_eq (show (N:ℝ)*(b.sigma*‖scalar x E b w‖)*(M*N) = _ by ring))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hs.le) (Nat.cast_nonneg _)) hh

#print axioms microWard
#print axioms microWardBound
end PolynomialWigner.Paper45
