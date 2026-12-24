import PolynomialWigner.BivariateCumulant

/-!
# Taylor estimates for genuine mixed partial derivatives

A coherent derivative family supplies actual one-variable `HasDerivAt` proofs
in each coordinate. Smoothness of the slices and all iterated derivative
identities are derived here, rather than asserted as Taylor approximations.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- A function together with its actual mixed derivatives. The data assert
ordinary differentiability in each coordinate, not a cumulant or Taylor law. -/
structure BivariateSmoothJet where
  value : (ℕ × ℕ) → ℝ → ℝ → ℂ
  deriv_x : ∀ p x y, HasDerivAt (fun t => value p t y) (value (p.1 + 1, p.2) x y) x
  deriv_y : ∀ p x y, HasDerivAt (fun t => value p x t) (value (p.1, p.2 + 1) x y) y

namespace BivariateSmoothJet
variable (F : BivariateSmoothJet)

theorem iterated_x (p : ℕ × ℕ) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t => F.value p t y) x = F.value (p.1 + n, p.2) x y := by
  induction n generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t => F.value p t y) = fun t => F.value (p.1 + 1, p.2) t y :=
      funext (fun t => (F.deriv_x p t y).deriv)
    rw [hd, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

theorem iterated_y (p : ℕ × ℕ) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun t => F.value p x t) y = F.value (p.1, p.2 + n) x y := by
  induction n generalizing p with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t => F.value p x t) = fun t => F.value (p.1, p.2 + 1) x t :=
      funext (fun t => (F.deriv_y p x t).deriv)
    rw [hd, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 n]

theorem contDiff_x (p : ℕ × ℕ) (n : ℕ) (y : ℝ) :
    ContDiff ℝ n (fun x => F.value p x y) := by
  induction n generalizing p with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun x => (F.deriv_x p x y).continuousAt))
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiff_succ_iff_deriv]
    refine ⟨fun x => (F.deriv_x p x y).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun t => F.value p t y) = fun t => F.value (p.1 + 1, p.2) t y :=
      funext (fun t => (F.deriv_x p t y).deriv)
    rw [hd]
    exact ih _

theorem contDiff_y (p : ℕ × ℕ) (n : ℕ) (x : ℝ) :
    ContDiff ℝ n (fun y => F.value p x y) := by
  induction n generalizing p with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun y => (F.deriv_y p x y).continuousAt))
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiff_succ_iff_deriv]
    refine ⟨fun y => (F.deriv_y p x y).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun t => F.value p x t) = fun t => F.value (p.1, p.2 + 1) x t :=
      funext (fun t => (F.deriv_y p x t).deriv)
    rw [hd]
    exact ih _

/-- Shifting a derivative family is again an actual mixed derivative family. -/
def shift (q : ℕ × ℕ) : BivariateSmoothJet where
  value p x y := F.value (q.1 + p.1, q.2 + p.2) x y
  deriv_x p x y := by simpa [Nat.add_assoc] using F.deriv_x (q.1+p.1,q.2+p.2) x y
  deriv_y p x y := by simpa [Nat.add_assoc] using F.deriv_y (q.1+p.1,q.2+p.2) x y

/-- The rectangular Taylor polynomial equals successive one-variable Taylor
expansions, with actual mixed derivatives as coefficients. -/
theorem polynomial_eq_successive_taylor (L : ℕ × ℕ) (x y : ℝ) :
    bivariatePolynomial (bivariateTaylorCoefficient (fun p => F.value p 0 0)) L x y =
      ∑ n ∈ Finset.range (L.1 + 1), ((n.factorial : ℝ)⁻¹ * x ^ n) •
        scalarTaylor (fun t => F.value (n,0) 0 t) L.2 y := by
  unfold bivariatePolynomial cumulantRectangle
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n hn
  unfold scalarTaylor
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [F.iterated_y]
  simp only [Nat.zero_add, bivariateTaylorCoefficient, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
  ring

set_option maxHeartbeats 400000 in
/-- Quantitative two-coordinate Taylor remainder with local derivative bounds
on the box containing the segment from the origin to `(x,y)`. -/
theorem taylor_remainder (L : ℕ × ℕ) (x y C : ℝ)
    (hC : ∀ p ∈ cumulantRectangle (L.1 + 1, L.2 + 1),
      ∀ s t, |s| ≤ |x| → |t| ≤ |y| → ‖F.value p s t‖ ≤ C) :
    ‖F.value (0,0) x y -
      bivariatePolynomial (bivariateTaylorCoefficient (fun p => F.value p 0 0)) L x y‖ ≤
      C * |x| ^ (L.1 + 1) / (L.1.factorial : ℝ) +
        ∑ n ∈ Finset.range (L.1 + 1),
          (|x| ^ n / (n.factorial : ℝ)) *
            (C * |y| ^ (L.2 + 1) / (L.2.factorial : ℝ)) := by
  let T := scalarTaylor (fun t => F.value (0,0) t y) L.1 x
  have hx : ‖F.value (0,0) x y - T‖ ≤
      C * |x| ^ (L.1+1) / (L.1.factorial : ℝ) := by
    apply scalarTaylor_remainder (f := fun t => F.value (0,0) t y)
      (n := L.1) (x := x) (C := C) (F.contDiff_x (0,0) (L.1+1) y)
    intro t ht
    have heq := F.iterated_x (0,0) (L.1+1) t y
    simp only [Nat.zero_add] at heq
    rw [heq]
    exact hC (L.1+1,0) (by simp) t y ht le_rfl
  have hy : ∀ n ∈ Finset.range (L.1+1),
      ‖F.value (n,0) 0 y - scalarTaylor (fun t => F.value (n,0) 0 t) L.2 y‖ ≤
        C * |y| ^ (L.2+1) / (L.2.factorial : ℝ) := by
    intro n hn
    apply scalarTaylor_remainder (f := fun t => F.value (n,0) 0 t)
      (n := L.2) (x := y) (C := C) (F.contDiff_y (n,0) (L.2+1) 0)
    intro t ht
    have heq := F.iterated_y (n,0) (L.2+1) 0 t
    simp only [Nat.zero_add] at heq
    rw [heq]
    apply hC (n,L.2+1)
    · simp only [mem_cumulantRectangle]
      constructor <;> have hn' := Finset.mem_range.mp hn <;> omega
    · simp
    · exact ht
  have hTeq : T = ∑ n ∈ Finset.range (L.1+1),
      ((n.factorial : ℝ)⁻¹ * x ^ n) • F.value (n,0) 0 y := by
    dsimp [T, scalarTaylor]
    apply Finset.sum_congr rfl
    intro n hn
    have heq := F.iterated_x (0,0) n 0 y
    simp only [Nat.zero_add] at heq
    exact congrArg (fun z => ((n.factorial : ℝ)⁻¹ * x ^ n) • z) heq
  calc
    ‖F.value (0,0) x y -
      bivariatePolynomial (bivariateTaylorCoefficient (fun p => F.value p 0 0)) L x y‖ ≤
        ‖F.value (0,0) x y - T‖ +
          ‖T - bivariatePolynomial (bivariateTaylorCoefficient (fun p => F.value p 0 0)) L x y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ T _
    _ ≤ _ := by
      apply add_le_add hx
      rw [F.polynomial_eq_successive_taylor]
      rw [hTeq]
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n hn
      rw [← smul_sub, norm_smul]
      have ha : ‖(n.factorial : ℝ)⁻¹ * x ^ n‖ = |x| ^ n / (n.factorial : ℝ) := by
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, Nat.abs_cast]
        ring
      rw [ha]
      exact mul_le_mul_of_nonneg_left (hy n hn) (by positivity)

/-- The same estimate applies to every differentiated polynomial in the
joint cumulant expansion, with its reduced coordinate degrees. -/
theorem differentiated_taylor_remainder (L q : ℕ × ℕ)
    (hq : q.1 ≤ L.1 ∧ q.2 ≤ L.2) (x y C : ℝ)
    (hC : ∀ p ∈ cumulantRectangle (L.1 + 1, L.2 + 1),
      ∀ s t, |s| ≤ |x| → |t| ≤ |y| → ‖F.value p s t‖ ≤ C) :
    ‖F.value q x y -
      bivariatePolynomialJet (bivariateTaylorCoefficient (fun p => F.value p 0 0)) L q x y‖ ≤
      C * |x| ^ (L.1 - q.1 + 1) / ((L.1-q.1).factorial : ℝ) +
        ∑ n ∈ Finset.range (L.1-q.1+1),
          (|x| ^ n / (n.factorial : ℝ)) *
            (C * |y| ^ (L.2-q.2+1) / ((L.2-q.2).factorial : ℝ)) := by
  rw [bivariatePolynomialJet_taylor _ L q hq]
  have h := (F.shift q).taylor_remainder (L.1-q.1,L.2-q.2) x y C
  apply h
  intro p hp s t hs ht
  apply hC (q.1+p.1,q.2+p.2) _ s t hs ht
  simp only [mem_cumulantRectangle] at hp ⊢
  constructor <;> omega

end BivariateSmoothJet
/-- The explicit rectangular Taylor error bound. -/
def bivariateTaylorError (L : ℕ × ℕ) (C x y : ℝ) : ℝ :=
  C * |x| ^ (L.1 + 1) / (L.1.factorial : ℝ) +
    ∑ n ∈ Finset.range (L.1 + 1), (|x| ^ n / (n.factorial : ℝ)) *
      (C * |y| ^ (L.2 + 1) / (L.2.factorial : ℝ))

section ExpectedBivariateRemainder
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Full smooth joint-cumulant expansion of a correlated two-coordinate block,
with explicit quantitative Taylor remainder. `F` carries proofs of the actual
mixed derivatives. A local derivative bound on each random coordinate box is
sufficient; independence between the two scalar coordinates is never assumed. -/
theorem bivariate_smooth_cumulant_expansion (h₀ : Ω → ℂ) (X Y : Ω → ℝ)
    (F : BivariateSmoothJet) (L : ℕ × ℕ) (C : Ω → ℝ)
    (hi : ∀ p ∈ cumulantRectangle L,
      Integrable (fun ω => (X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2) μ)
    (hid : ∀ p ∈ cumulantRectangle L,
      Integrable (fun ω => h₀ ω * ((X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2)) μ)
    (hif : Integrable (fun ω => h₀ ω * F.value (0,0) (X ω) (Y ω)) μ)
    (hiF : ∀ q ∈ cumulantRectangle L,
      Integrable (fun ω => F.value q (X ω) (Y ω)) μ)
    (hC : ∀ ω p, p ∈ cumulantRectangle (L.1 + 1,L.2 + 1) →
      ∀ s t, |s| ≤ |X ω| → |t| ≤ |Y ω| → ‖F.value p s t‖ ≤ C ω)
    (hA : Integrable (fun ω => ‖h₀ ω‖ * bivariateTaylorError L (C ω) (X ω) (Y ω)) μ)
    (hB : ∀ q ∈ cumulantRectangle L, Integrable
      (fun ω => bivariateTaylorError (L.1-q.1,L.2-q.2) (C ω) (X ω) (Y ω)) μ) :
    let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
    ∃ R : ℂ,
      (∫ ω, h₀ ω * F.value (0,0) (X ω) (Y ω) ∂μ) =
        (∑ q ∈ cumulantRectangle L, K q * ∫ ω, F.value q (X ω) (Y ω) ∂μ) + R ∧
      ‖R‖ ≤ (∫ ω, ‖h₀ ω‖ * bivariateTaylorError L (C ω) (X ω) (Y ω) ∂μ) +
        ∑ q ∈ cumulantRectangle L, ‖K q‖ *
          ∫ ω, bivariateTaylorError (L.1-q.1,L.2-q.2) (C ω) (X ω) (Y ω) ∂μ := by
  dsimp only
  let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
  let c := bivariateTaylorCoefficient (fun p => F.value p 0 0)
  let P := fun ω => bivariatePolynomial c L (X ω) (Y ω)
  let PJ := fun q ω => bivariatePolynomialJet c L q (X ω) (Y ω)
  let R := (∫ ω, h₀ ω * F.value (0,0) (X ω) (Y ω) ∂μ) -
    ∑ q ∈ cumulantRectangle L, K q * ∫ ω, F.value q (X ω) (Y ω) ∂μ
  refine ⟨R, ?_, ?_⟩
  · dsimp [R]
    ring
  have hP := bivariatePolynomial_weighted_integrable μ h₀
    (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)) c L hid
  have hPJ q := bivariatePolynomialJet_integrable μ
    (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)) c L q hi
  have hPoly : (∫ ω, h₀ ω * P ω ∂μ) =
      ∑ q ∈ cumulantRectangle L, K q * ∫ ω, PJ q ω ∂μ :=
    bivariateCumulant_polynomial μ h₀ (fun ω => (X ω : ℂ))
      (fun ω => (Y ω : ℂ)) c L hi hid
  have hdiff : ∀ q ∈ cumulantRectangle L,
      (∫ ω, F.value q (X ω) (Y ω) - PJ q ω ∂μ) =
        (∫ ω, F.value q (X ω) (Y ω) ∂μ) - ∫ ω, PJ q ω ∂μ := by
    intro q hq
    exact integral_sub (hiF q hq) (hPJ q)
  have hR : R = (∫ ω, h₀ ω * (F.value (0,0) (X ω) (Y ω) - P ω) ∂μ) -
      ∑ q ∈ cumulantRectangle L, K q *
        ∫ ω, F.value q (X ω) (Y ω) - PJ q ω ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hif hP]
    have hs : (∑ q ∈ cumulantRectangle L, K q *
        ∫ ω, F.value q (X ω) (Y ω) - PJ q ω ∂μ) =
        (∑ q ∈ cumulantRectangle L, K q * ∫ ω, F.value q (X ω) (Y ω) ∂μ) -
          ∑ q ∈ cumulantRectangle L, K q * ∫ ω, PJ q ω ∂μ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      rw [hdiff q hq, mul_sub]
    rw [hs, hPoly]
    dsimp [R]
    ring
  rw [hR]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply norm_integral_le_of_norm_le hA
    apply Filter.Eventually.of_forall
    intro ω
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact F.taylor_remainder L (X ω) (Y ω) (C ω) (hC ω)
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q hq
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le (hB q hq)
    apply Filter.Eventually.of_forall
    intro ω
    exact F.differentiated_taylor_remainder L q ((mem_cumulantRectangle L q).mp hq)
      (X ω) (Y ω) (C ω) (hC ω)

/-- The usual total-order version of the smooth correlated two-coordinate
expansion. All rectangular terms of excessive total order are moved into the
explicit remainder; `higher_cumulant_order` proves their order is at least
`L+2`. -/
theorem bivariate_smooth_cumulant_total_order (h₀ : Ω → ℂ) (X Y : Ω → ℝ)
    (F : BivariateSmoothJet) (L : ℕ) (C : Ω → ℝ)
    (hi : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => (X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2) μ)
    (hid : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => h₀ ω * ((X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2)) μ)
    (hif : Integrable (fun ω => h₀ ω * F.value (0,0) (X ω) (Y ω)) μ)
    (hiF : ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun ω => F.value q (X ω) (Y ω)) μ)
    (hC : ∀ ω p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |X ω| → |t| ≤ |Y ω| → ‖F.value p s t‖ ≤ C ω)
    (hCi : Integrable C μ)
    (hA : Integrable (fun ω => ‖h₀ ω‖ * bivariateTaylorError (L,L) (C ω) (X ω) (Y ω)) μ)
    (hB : ∀ q ∈ cumulantRectangle (L,L), Integrable
      (fun ω => bivariateTaylorError (L-q.1,L-q.2) (C ω) (X ω) (Y ω)) μ) :
    let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
    ∃ R : ℂ,
      (∫ ω, h₀ ω * F.value (0,0) (X ω) (Y ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, K q * ∫ ω, F.value q (X ω) (Y ω) ∂μ) + R ∧
      ‖R‖ ≤ ((∫ ω, ‖h₀ ω‖ * bivariateTaylorError (L,L) (C ω) (X ω) (Y ω) ∂μ) +
        ∑ q ∈ cumulantRectangle (L,L), ‖K q‖ *
          ∫ ω, bivariateTaylorError (L-q.1,L-q.2) (C ω) (X ω) (Y ω) ∂μ) +
            ∑ q ∈ cumulantHigherOrders L, ‖K q‖ * ∫ ω, C ω ∂μ := by
  dsimp only
  let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
  obtain ⟨R,hR,hb⟩ := bivariate_smooth_cumulant_expansion μ h₀ X Y F (L,L) C
    hi hid hif hiF hC hA hB
  obtain ⟨R',hR',hb'⟩ := truncate_bivariate_cumulant_sum L K
    (fun q => ∫ ω, F.value q (X ω) (Y ω) ∂μ) _ R hR
  refine ⟨R',hR', hb'.trans ?_⟩
  apply add_le_add hb
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le hCi
  apply Filter.Eventually.of_forall
  intro ω
  apply hC ω q _ (X ω) (Y ω) le_rfl le_rfl
  have hp := (mem_cumulantRectangle (L,L) q).mp (Finset.mem_filter.mp hq).1
  simp only [mem_cumulantRectangle]
  constructor <;> omega

end ExpectedBivariateRemainder

end PolynomialWigner
