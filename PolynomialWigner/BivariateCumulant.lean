import PolynomialWigner.TaylorCumulant

/-!
# Cumulant integration by parts for a correlated two-coordinate block

Multiplicity indices record how many times each coordinate occurs. No
independence between these coordinates is used.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- All coordinatewise smaller multiplicity indices, including the index itself. -/
def cumulantRectangle (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (p.1 + 1)).product (Finset.range (p.2 + 1))

@[simp] theorem mem_cumulantRectangle (p q : ℕ × ℕ) :
    q ∈ cumulantRectangle p ↔ q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  simp [cumulantRectangle, Nat.lt_succ_iff]

/-- Binomial factor for selecting occurrences of the two coordinates. -/
def bivariateChoose (p q : ℕ × ℕ) : ℂ := (p.1.choose q.1 : ℂ) * (p.2.choose q.2 : ℂ)

/-- The joint cumulant with a distinguished variable and prescribed numbers
of occurrences of each of the two block coordinates. -/
def bivariateCumulant (m d : (ℕ × ℕ) → ℂ) (p : ℕ × ℕ) : ℂ :=
  d p - ∑ q ∈ cumulantRectangle p,
    if _h : q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 < p.1 + p.2 then
      bivariateChoose p q * bivariateCumulant m d q * m (p.1 - q.1, p.2 - q.2)
    else 0
termination_by p.1 + p.2
decreasing_by exact _h.2.2

/-- The defining recursion excludes exactly the full distinguished block. -/
theorem bivariateCumulant_rec (m d : (ℕ × ℕ) → ℂ) (p : ℕ × ℕ) :
    bivariateCumulant m d p = d p - ∑ q ∈ (cumulantRectangle p).erase p,
      bivariateChoose p q * bivariateCumulant m d q * m (p.1 - q.1, p.2 - q.2) := by
  rw [bivariateCumulant]
  congr 1
  have hp : p ∈ cumulantRectangle p := by simp
  rw [← Finset.sum_erase_add (s := cumulantRectangle p) (a := p) _ hp]
  simp only [lt_self_iff_false, and_false, ↓reduceDIte, add_zero]
  apply Finset.sum_congr rfl
  intro q hq
  have hqp := (mem_cumulantRectangle p q).mp (Finset.mem_of_mem_erase hq)
  have hne := Finset.ne_of_mem_erase hq
  have hs : q.1 + q.2 < p.1 + p.2 := by
    have hn : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
      by_contra hn
      push_neg at hn
      exact hne (Prod.ext hn.1 hn.2)
    omega
  simp [hqp.1, hqp.2, hs]

/-- All-orders distinguished moment expansion for a correlated coordinate pair. -/
theorem bivariateCumulant_moment (m d : (ℕ × ℕ) → ℂ) (hm : m (0, 0) = 1)
    (p : ℕ × ℕ) :
    d p = ∑ q ∈ cumulantRectangle p,
      bivariateChoose p q * bivariateCumulant m d q * m (p.1 - q.1, p.2 - q.2) := by
  have hp : p ∈ cumulantRectangle p := by simp
  rw [← Finset.sum_erase_add (s := cumulantRectangle p) (a := p) _ hp]
  simp only [bivariateChoose, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, hm, mul_one]
  rw [bivariateCumulant_rec]
  unfold bivariateChoose
  ring

/-- Terms beyond a monomial's coordinate degrees vanish, allowing a common
rectangular derivative truncation for an arbitrary polynomial. -/
theorem bivariateCumulant_moment_of_le (m d : (ℕ × ℕ) → ℂ) (hm : m (0, 0) = 1)
    (p L : ℕ × ℕ) (hp : p.1 ≤ L.1 ∧ p.2 ≤ L.2) :
    d p = ∑ q ∈ cumulantRectangle L,
      bivariateChoose p q * bivariateCumulant m d q * m (p.1 - q.1, p.2 - q.2) := by
  rw [bivariateCumulant_moment m d hm p]
  apply Finset.sum_subset
  · intro q hq
    have h := (mem_cumulantRectangle p q).mp hq
    exact (mem_cumulantRectangle L q).mpr ⟨h.1.trans hp.1, h.2.trans hp.2⟩
  · intro q hq hqp
    have hn : p.1 < q.1 ∨ p.2 < q.2 := by
      simp only [mem_cumulantRectangle, not_and_or, not_le] at hqp
      exact hqp
    rcases hn with h | h <;> simp [bivariateChoose, Nat.choose_eq_zero_of_lt h]


/-- Explicit finite moment-polynomial majorant for a multiplicity-index
joint cumulant. -/
def bivariateCumulantMajorant (M D : (ℕ × ℕ) → ℝ) (p : ℕ × ℕ) : ℝ :=
  D p + ∑ q ∈ cumulantRectangle p,
    if _h : q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 < p.1 + p.2 then
      ((p.1.choose q.1 : ℝ) * (p.2.choose q.2 : ℝ)) *
        bivariateCumulantMajorant M D q * M (p.1-q.1,p.2-q.2)
    else 0
termination_by p.1+p.2
decreasing_by exact _h.2.2

/-- Joint cumulants of a correlated pair have their total-order scale. -/
theorem norm_bivariateCumulant_le_scaled (m d : (ℕ × ℕ) → ℂ)
    (M D : (ℕ × ℕ) → ℝ) (r : ℝ)
    (hm : ∀ p, ‖m p‖ ≤ r ^ (p.1+p.2) * M p)
    (hd : ∀ p, ‖d p‖ ≤ r ^ (p.1+p.2+1) * D p) (p : ℕ × ℕ) :
    ‖bivariateCumulant m d p‖ ≤ r ^ (p.1+p.2+1) * bivariateCumulantMajorant M D p := by
  rw [bivariateCumulant, bivariateCumulantMajorant, mul_add, Finset.mul_sum]
  apply (norm_sub_le _ _).trans
  apply add_le_add (hd p)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  by_cases hs : q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1+q.2 < p.1+p.2
  · simp only [hs.1, hs.2.1, hs.2.2, true_and, ↓reduceDIte, norm_mul]
    have ih := norm_bivariateCumulant_le_scaled m d M D r hm hd q
    have hnorm : ‖bivariateChoose p q‖ = (p.1.choose q.1 : ℝ) * (p.2.choose q.2 : ℝ) := by
      simp [bivariateChoose]
    calc
      ‖bivariateChoose p q‖ * ‖bivariateCumulant m d q‖ * ‖m (p.1-q.1,p.2-q.2)‖ ≤
          (‖bivariateChoose p q‖ * (r ^ (q.1+q.2+1) * bivariateCumulantMajorant M D q)) *
            (r ^ ((p.1-q.1)+(p.2-q.2)) * M (p.1-q.1,p.2-q.2)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
        · exact hm _
        · exact norm_nonneg _
        · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans ih)
      _ = r ^ (p.1+p.2+1) *
          (((p.1.choose q.1 : ℝ) * (p.2.choose q.2 : ℝ)) *
            bivariateCumulantMajorant M D q * M (p.1-q.1,p.2-q.2)) := by
        rw [hnorm, show p.1+p.2+1 = (q.1+q.2+1)+((p.1-q.1)+(p.2-q.2)) by omega, pow_add]
        ring
  · simp [hs]
termination_by p.1+p.2
decreasing_by exact hs.2.2


/-- Derivative multiplicities of total order at most `L`. -/
def cumulantTotalOrders (L : ℕ) : Finset (ℕ × ℕ) :=
  (cumulantRectangle (L,L)).filter (fun q => q.1+q.2 ≤ L)

/-- The higher total orders in a rectangular derivative truncation. -/
def cumulantHigherOrders (L : ℕ) : Finset (ℕ × ℕ) :=
  (cumulantRectangle (L,L)).filter (fun q => ¬ q.1+q.2 ≤ L)

/-- Passing from the rectangular expansion to the usual total-order
truncation introduces exactly the explicitly bounded higher-cumulant terms. -/
theorem truncate_bivariate_cumulant_sum (L : ℕ) (K A : (ℕ × ℕ) → ℂ) (x R : ℂ)
    (hx : x = (∑ q ∈ cumulantRectangle (L,L), K q * A q) + R) :
    ∃ R' : ℂ, x = (∑ q ∈ cumulantTotalOrders L, K q * A q) + R' ∧
      ‖R'‖ ≤ ‖R‖ + ∑ q ∈ cumulantHigherOrders L, ‖K q‖ * ‖A q‖ := by
  let H := ∑ q ∈ cumulantHigherOrders L, K q * A q
  refine ⟨R+H, ?_, ?_⟩
  · have hs : (∑ q ∈ cumulantTotalOrders L, K q * A q) + H =
        ∑ q ∈ cumulantRectangle (L,L), K q * A q := by
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hx, ← hs]
    ring
  · apply (norm_add_le _ _).trans
    apply add_le_add_left
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q hq
    exact le_of_eq (norm_mul _ _)

/-- Every cumulant moved into the total-order remainder has order at least
`L+2`, counting the distinguished entry. -/
theorem higher_cumulant_order (L : ℕ) (q : ℕ × ℕ) (hq : q ∈ cumulantHigherOrders L) :
    L + 2 ≤ q.1+q.2+1 := by
  have h := (Finset.mem_filter.mp hq).2
  omega

/-- Test polynomial evaluated at two coordinates. -/
def bivariatePolynomial (c : (ℕ × ℕ) → ℂ) (L : ℕ × ℕ) (x y : ℂ) : ℂ :=
  ∑ p ∈ cumulantRectangle L, c p * x ^ p.1 * y ^ p.2

/-- Explicit mixed derivative of a bivariate polynomial. -/
def bivariatePolynomialJet (c : (ℕ × ℕ) → ℂ) (L q : ℕ × ℕ) (x y : ℂ) : ℂ :=
  ∑ p ∈ cumulantRectangle L,
    c p * (p.1.descFactorial q.1 : ℂ) * (p.2.descFactorial q.2 : ℂ) *
      x ^ (p.1 - q.1) * y ^ (p.2 - q.2)

/-- These jets are the actual nested formal derivatives in the two variables. -/
theorem bivariatePolynomialJet_eq_derivatives (c : (ℕ × ℕ) → ℂ) (L q : ℕ × ℕ) (x y : ℂ) :
    bivariatePolynomialJet c L q x y =
      (Polynomial.derivative^[q.1] (cumulantPolynomial
        (fun n => (Polynomial.derivative^[q.2]
          (cumulantPolynomial (fun m => c (n, m)) L.2)).eval y) L.1)).eval x := by
  rw [cumulantPolynomial_derivative_eval]
  simp_rw [cumulantPolynomial_derivative_eval]
  unfold bivariatePolynomialJet cumulantRectangle
  rw [Finset.product_eq_sprod, Finset.sum_product (Finset.range (L.1 + 1)) (Finset.range (L.2 + 1))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  ring

/-- Algebraic Taylor-coefficient shift under differentiation. -/
theorem factorial_sum_shift (a : ℕ → ℂ) (L k : ℕ) (hk : k ≤ L) (x : ℂ) :
    (∑ n ∈ Finset.range (L + 1), (n.factorial : ℂ)⁻¹ * a n *
      (n.descFactorial k : ℂ) * x ^ (n - k)) =
      ∑ j ∈ Finset.range (L - k + 1), (j.factorial : ℂ)⁻¹ * a (k + j) * x ^ j := by
  have hL : L + 1 = k + (L - k + 1) := by omega
  rw [hL, Finset.sum_range_add]
  have hz : (∑ n ∈ Finset.range k, (n.factorial : ℂ)⁻¹ * a n *
      (n.descFactorial k : ℂ) * x ^ (n - k)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
  rw [hz, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_sub_cancel_left]
  calc
    ((↑(k + j).factorial)⁻¹ * a (k + j)) * ↑((k + j).descFactorial k) * x ^ j =
        ((↑(k + j).factorial)⁻¹ * ↑((k + j).descFactorial k)) * a (k + j) * x ^ j := by ring
    _ = _ := by rw [factorial_inv_mul_descFactorial]

/-- Normalized bivariate Taylor coefficients. -/
def bivariateTaylorCoefficient (a : (ℕ × ℕ) → ℂ) (p : ℕ × ℕ) : ℂ :=
  (p.1.factorial : ℂ)⁻¹ * (p.2.factorial : ℂ)⁻¹ * a p

/-- The differentiated bivariate Taylor polynomial has the shifted Taylor
coefficients and correspondingly reduced coordinate degrees. -/
theorem bivariatePolynomialJet_taylor (a : (ℕ × ℕ) → ℂ) (L q : ℕ × ℕ)
    (hq : q.1 ≤ L.1 ∧ q.2 ≤ L.2) (x y : ℂ) :
    bivariatePolynomialJet (bivariateTaylorCoefficient a) L q x y =
      bivariatePolynomial
        (bivariateTaylorCoefficient (fun p => a (q.1 + p.1, q.2 + p.2)))
        (L.1 - q.1, L.2 - q.2) x y := by
  unfold bivariatePolynomialJet bivariatePolynomial cumulantRectangle bivariateTaylorCoefficient
  rw [Finset.product_eq_sprod, Finset.sum_product,
    Finset.product_eq_sprod, Finset.sum_product]
  change (∑ n ∈ Finset.range (L.1 + 1), ∑ m ∈ Finset.range (L.2 + 1),
    ((n.factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹ * a (n,m)) *
      (n.descFactorial q.1 : ℂ) * (m.descFactorial q.2 : ℂ) *
        x ^ (n-q.1) * y ^ (m-q.2)) = _
  trans ∑ n ∈ Finset.range (L.1 + 1), (n.factorial : ℂ)⁻¹ *
      (∑ m ∈ Finset.range (L.2 + 1), (m.factorial : ℂ)⁻¹ * a (n,m) *
        (m.descFactorial q.2 : ℂ) * y ^ (m-q.2)) *
          (n.descFactorial q.1 : ℂ) * x ^ (n-q.1)
  · apply Finset.sum_congr rfl
    intro n hn
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  · simp_rw [factorial_sum_shift (fun m => a (_,m)) L.2 q.2 hq.2 y]
    rw [factorial_sum_shift _ L.1 q.1 hq.1 x]
    apply Finset.sum_congr rfl
    intro n hn
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    ring

section RandomPair
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (h₀ X Y : Ω → ℂ)

def bivariateMoment (p : ℕ × ℕ) : ℂ := ∫ ω, X ω ^ p.1 * Y ω ^ p.2 ∂μ

def distinguishedBivariateMoment (p : ℕ × ℕ) : ℂ :=
  ∫ ω, h₀ ω * (X ω ^ p.1 * Y ω ^ p.2) ∂μ

@[simp] theorem bivariateMoment_zero : bivariateMoment μ X Y (0, 0) = 1 := by
  simp [bivariateMoment]


omit [IsProbabilityMeasure μ] in
/-- Every mixed polynomial derivative is integrable under the rectangular
mixed-moment assumptions. -/
theorem bivariatePolynomialJet_integrable (c : (ℕ × ℕ) → ℂ) (L q : ℕ × ℕ)
    (hi : ∀ p ∈ cumulantRectangle L, Integrable (fun ω => X ω ^ p.1 * Y ω ^ p.2) μ) :
    Integrable (fun ω => bivariatePolynomialJet c L q (X ω) (Y ω)) μ := by
  unfold bivariatePolynomialJet
  apply integrable_finset_sum
  intro p hp
  have hp' := (mem_cumulantRectangle L p).mp hp
  have hsub : (p.1 - q.1,p.2 - q.2) ∈ cumulantRectangle L := by
    simp only [mem_cumulantRectangle]
    constructor <;> omega
  convert (hi _ hsub).const_mul
    (c p * (p.1.descFactorial q.1 : ℂ) * (p.2.descFactorial q.2 : ℂ)) using 1
  funext ω
  ring

omit [IsProbabilityMeasure μ] in
/-- Integrability after multiplication by the distinguished block entry. -/
theorem bivariatePolynomial_weighted_integrable (c : (ℕ × ℕ) → ℂ) (L : ℕ × ℕ)
    (hi : ∀ p ∈ cumulantRectangle L,
      Integrable (fun ω => h₀ ω * (X ω ^ p.1 * Y ω ^ p.2)) μ) :
    Integrable (fun ω => h₀ ω * bivariatePolynomial c L (X ω) (Y ω)) μ := by
  unfold bivariatePolynomial
  simp_rw [Finset.mul_sum]
  apply integrable_finset_sum
  intro p hp
  convert (hi p hp).const_mul (c p) using 1
  funext ω
  ring

/-- Exact differential-form joint-cumulant expansion for every two-variable
polynomial. Dependence of `X` and `Y` is unrestricted. -/
theorem bivariateCumulant_polynomial (c : (ℕ × ℕ) → ℂ) (L : ℕ × ℕ)
    (hi : ∀ p ∈ cumulantRectangle L, Integrable (fun ω => X ω ^ p.1 * Y ω ^ p.2) μ)
    (hid : ∀ p ∈ cumulantRectangle L,
      Integrable (fun ω => h₀ ω * (X ω ^ p.1 * Y ω ^ p.2)) μ) :
    (∫ ω, h₀ ω * bivariatePolynomial c L (X ω) (Y ω) ∂μ) =
      ∑ q ∈ cumulantRectangle L,
        bivariateCumulant (bivariateMoment μ X Y) (distinguishedBivariateMoment μ h₀ X Y) q /
          ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
            ∫ ω, bivariatePolynomialJet c L q (X ω) (Y ω) ∂μ := by
  unfold bivariatePolynomial
  simp_rw [Finset.mul_sum, show ∀ p ω, h₀ ω * (c p * X ω ^ p.1 * Y ω ^ p.2) =
    c p * (h₀ ω * (X ω ^ p.1 * Y ω ^ p.2)) by intros; ring]
  rw [integral_finset_sum _ (fun p hp => (hid p hp).const_mul (c p))]
  simp_rw [integral_const_mul]
  change (∑ p ∈ cumulantRectangle L, c p * distinguishedBivariateMoment μ h₀ X Y p) = _
  trans ∑ p ∈ cumulantRectangle L, c p *
    ∑ q ∈ cumulantRectangle L, bivariateChoose p q *
      bivariateCumulant (bivariateMoment μ X Y) (distinguishedBivariateMoment μ h₀ X Y) q *
        bivariateMoment μ X Y (p.1 - q.1, p.2 - q.2)
  · apply Finset.sum_congr rfl
    intro p hp
    rw [bivariateCumulant_moment_of_le (bivariateMoment μ X Y)
      (distinguishedBivariateMoment μ h₀ X Y) (bivariateMoment_zero μ X Y) p L
      ((mem_cumulantRectangle L p).mp hp)]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    unfold bivariatePolynomialJet
    have hi' : ∀ p ∈ cumulantRectangle L,
        Integrable (fun ω => c p * (p.1.descFactorial q.1 : ℂ) *
          (p.2.descFactorial q.2 : ℂ) * X ω ^ (p.1 - q.1) * Y ω ^ (p.2 - q.2)) μ := by
      intro p hp
      have hp' := (mem_cumulantRectangle L p).mp hp
      have hsub : (p.1 - q.1, p.2 - q.2) ∈ cumulantRectangle L := by
        simp only [mem_cumulantRectangle]
        constructor <;> omega
      convert (hi _ hsub).const_mul (c p * (p.1.descFactorial q.1 : ℂ) *
          (p.2.descFactorial q.2 : ℂ)) using 1
      funext ω
      ring
    rw [integral_finset_sum _ hi']
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [show (fun ω => c p * (p.1.descFactorial q.1 : ℂ) *
          (p.2.descFactorial q.2 : ℂ) * X ω ^ (p.1 - q.1) * Y ω ^ (p.2 - q.2)) =
      (fun ω => (c p * (p.1.descFactorial q.1 : ℂ) * (p.2.descFactorial q.2 : ℂ)) *
        (X ω ^ (p.1 - q.1) * Y ω ^ (p.2 - q.2))) by funext ω; ring]
    rw [integral_const_mul]
    have h₁ := descFactorial_div_factorial p.1 q.1
    have h₂ := descFactorial_div_factorial p.2 q.2
    unfold bivariateMoment bivariateChoose
    rw [← h₁, ← h₂]
    ring

end RandomPair
end PolynomialWigner
