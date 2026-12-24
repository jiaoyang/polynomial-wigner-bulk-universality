import PolynomialWigner_Paper.HigherBound
import PolynomialWigner_Paper.Localization

/-! Proposition A.5. The stronger estimate higherBound uses only the
two extreme powers. The bound below gives the literal lower-moment sum.
The unweighted estimate holds with a deterministic constant. -/
noncomputable section
open Filter MeasureTheory Matrix
open scoped Matrix.L2OpNorm
namespace PolynomialWigner.Paper45
variable {N k d : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Pencil k (Fintype.card κ)} {p : NCPolynomial k}
    (S : P.PolynomialSchurRealization p) (hp : SelfAdjointPolynomial p)
    (W : WignerInput k β Ω μ) (E : ℝ) (hr : ConditionR (S.fockSchurRealization hp).dysonData E)
set_option maxHeartbeats 1050000

theorem extremePowers {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hz : f 0 = 1) (n : ℕ) :
    x*(f n+x^n) ≤ 2 * ∑ i ∈ Finset.range (n+1), x^(i+1)*f (n-i) := by
  have h (i : ℕ) (hi : i ≤ n) : x^(i+1)*f (n-i) ≤
      ∑ j ∈ Finset.range (n+1), x^(j+1)*f (n-j) :=
    Finset.single_le_sum (f:=fun j => x^(j+1)*f (n-j)) (fun j _ => mul_nonneg
      (by positivity) (hf _)) (Finset.mem_range.mpr (by omega))
  have h1 := h 0 (Nat.zero_le n)
  have h2 := h n le_rfl
  simp only [Nat.sub_zero,zero_add,pow_one] at h1
  rw [Nat.sub_self,hz,mul_one,pow_succ] at h2
  linarith

theorem invN_le_gainRate (N : ℕ) {η : ℝ} (he : 0 < η) (hu : η ≤ 1) :
    (N:ℝ)⁻¹ ≤ gainRate N η := by
  by_cases hn : N = 0
  · simp [hn,gainRate,rho]
  have hp : 0 < (N:ℝ) := by positivity
  apply le_trans _ (le_div_self (show 0 ≤ rho N η by unfold rho; positivity)
    (by positivity) (Real.sqrt_le_one.mpr hu))
  rw [rho,one_div]
  exact (inv_le_inv₀ hp (mul_pos hp he)).mpr (mul_le_of_le_one_right hp.le hu)

include hr in
theorem higherCumulants :
    ∃ r : ℝ, 0 < r ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ M : ℝ,
    (∀ m n L : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ D : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
        ‖nonlinear W L (tests (N:=N) P z w A B m n)‖ ≤
          H * (∑ i ∈ Finset.range (m+n+1), psi N (height z w) ^ (i+1) *
            moment W P N z w A B (m+n-i)) + ((N:ℝ)^D)⁻¹) ∧
    (∀ L : ℕ, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ N : ℕ in atTop,
      ∀ z w : ℂ, Pair E r 1 γ N z w → ∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ M →
        ‖nonlinear W L (tests (N:=N) P z w A B 0 0)‖ ≤ H * gainRate N (height z w)) := by
  obtain ⟨r,ha,h⟩ := higherBound S hp W E hr
  refine ⟨r,ha,?_⟩
  intro γ hg hg' M
  specialize h γ hg hg' M
  constructor
  · intro m n L
    obtain ⟨H,hH,ht⟩ := h m n L
    refine ⟨H*2,by positivity,?_⟩
    intro D
    filter_upwards [ht D] with N hN
    intro z w hz A B hA hB
    apply (hN z w hz A B hA hB).trans
    have he : 0 < height z w := lt_min (abs_pos.mpr hz.2.2.1) (abs_pos.mpr hz.2.2.2.1)
    have hu : height z w ≤ 1 := (min_le_left _ _).trans hz.2.2.2.2.2.1
    have hx : 0 ≤ psi N (height z w) := by unfold psi; positivity
    have hf (i : ℕ) : 0 ≤ moment W P N z w A B i := integral_nonneg fun _ => by positivity
    have hz' : moment W P N z w A B 0 = 1 := by simp [moment]
    apply add_le_add _ le_rfl
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (gainRate_le he hu N)
      (add_nonneg (hf _) (pow_nonneg hx _))).trans (extremePowers hx _ hf hz' _)) hH
  intro L
  obtain ⟨H,hH,ht⟩ := h 0 0 L
  refine ⟨2*H+1,by positivity,?_⟩
  filter_upwards [ht 1] with N hN
  intro z w hz A B hA hB
  apply (hN z w hz A B hA hB).trans
  have he : 0 < height z w := lt_min (abs_pos.mpr hz.2.2.1) (abs_pos.mpr hz.2.2.2.1)
  have hu : height z w ≤ 1 := (min_le_left _ _).trans hz.2.2.2.2.2.1
  have hz' : moment W P N z w A B 0 = 1 := by simp [moment]
  simp only [Nat.zero_add,hz',pow_zero,pow_one]
  linarith [invN_le_gainRate N he hu]

#print axioms higherCumulants
end PolynomialWigner.Paper45
