import PolynomialWigner_Paper.Window
import PolynomialWigner.CanonicalSpectralRealization

/-! A basis-free closed spectral window. The rational cutoff n/(n+t^n)
tends to 1 at t=1 too, so no hypothesis on atoms at the endpoints is needed. -/
noncomputable section
open Filter Matrix
open scoped Topology
namespace PolynomialWigner.Paper45
variable {N : ℕ}
set_option maxHeartbeats 1200000

def weight (n : ℕ) (t : ℝ) := (n:ℝ) / (n + t^n)

theorem weight_limit (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n => weight n t) atTop (𝓝 (if t ≤ 1 then 1 else 0)) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn using by exact_mod_cast hn
  split
  next h =>
    have ha : Tendsto (fun n : ℕ => t^n/(n:ℝ)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => by positivity) _ tendsto_one_div_atTop_nhds_zero_nat
      exact fun n => div_le_div_of_nonneg_right (pow_le_one₀ ht h) (by positivity)
    have he : Tendsto (fun n : ℕ => 1 / (1 + t^n/(n:ℝ))) atTop (𝓝 1) := by
      simpa only [add_zero,div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div
        (tendsto_const_nhds.add ha) (by norm_num : (1:ℝ)+0 ≠ 0)
    apply he.congr'
    filter_upwards [hn] with n hn
    unfold weight
    field_simp
  next h =>
    have hl := lt_of_not_ge h
    have ha : Tendsto (fun n : ℕ => (n:ℝ)/t^n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hl
    apply squeeze_zero (fun n => by unfold weight; positivity) _ ha
    intro n
    have ht' : 0 < t := by linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))

def cutoffDen (H : Matrix (Fin N) (Fin N) ℂ) (E η : ℝ) (n : ℕ) :=
  (n:ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (((η:ℂ)⁻¹ • (H - (E:ℂ) • 1))^2)^n

def cutoff (H : Matrix (Fin N) (Fin N) ℂ) (E η : ℝ) (n : ℕ) :=
  (n:ℂ) • (cutoffDen H E η n)⁻¹

def diagU (U : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℝ) :=
  U * diagonal (fun i => (x i : ℂ)) * Uᴴ

theorem diagUMul (U : Matrix (Fin N) (Fin N) ℂ) (hu : Uᴴ*U=1) (x y : Fin N → ℝ) :
    diagU U x * diagU U y = diagU U (fun i => x i * y i) := by
  simp only [diagU,Matrix.mul_assoc,Complex.ofReal_mul]
  rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul,← Matrix.mul_assoc (diagonal _) (diagonal _),
    Matrix.diagonal_mul_diagonal]

theorem diagUPow (U : Matrix (Fin N) (Fin N) ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (x : Fin N → ℝ) (n : ℕ) :
    (diagU U x)^n = diagU U (fun i => (x i)^n) := by
  induction n with
  | zero => simp [diagU,hu']
  | succ n ih => rw [pow_succ,ih,diagUMul U hu]; simp only [pow_succ]

theorem cutoffSpectral (U : Matrix (Fin N) (Fin N) ℂ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1)
    (x : Fin N → ℝ) (E η : ℝ) (n : ℕ) :
    cutoff (diagU U x) E η n = diagU U (fun i => weight n (((x i - E)/η)^2)) := by
  let y := fun i => (x i - E)/η
  let t := fun i => (y i)^2
  let d := fun i => (n:ℝ)+(t i)^n
  have hn (i) : 0 < d i := by
    cases n with
    | zero => simp [d]
    | succ n => unfold d t; positivity
  have hshift : (η:ℂ)⁻¹ • (diagU U x - (E:ℂ) • 1) = diagU U y := by
    have he : diagonal (fun i => (y i : ℂ)) =
        (η:ℂ)⁻¹ • (diagonal (fun i => (x i : ℂ)) - (E:ℂ) • 1) := by
      ext i j
      by_cases h : i=j <;> simp [y,h,diagonal_apply,div_eq_mul_inv,mul_comm]
    unfold diagU
    rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu']
  have he : cutoffDen (diagU U x) E η n = diagU U d := by
    rw [cutoffDen,hshift,diagUPow U hu hu',diagUPow U hu hu']
    have ha : diagonal (fun i => (d i:ℂ)) =
        (n:ℂ) • 1 + diagonal (fun i => ((t i)^n:ℝ)) (α:=ℂ) := by
      ext i j
      by_cases h : i=j <;> simp [h,d,diagonal_apply]
    unfold diagU
    rw [ha,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu']
  have hi : (diagU U d)⁻¹ = diagU U (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagUMul U hu]
    simp [diagU, (hn _).ne',hu']
  rw [cutoff,he,hi]
  unfold diagU
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.diagonal_smul]
  simp [weight,d,t,y,div_eq_mul_inv,Pi.smul_def]

end PolynomialWigner.Paper45
