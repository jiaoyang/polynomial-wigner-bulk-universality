import PolynomialWigner.BivariateTaylor
import PolynomialWigner.BivariateEntryCumulant

/-!
# Quantitative smallness of entry-block cumulant remainders

Taylor errors are integrated using the actual entry norm moments. Every term
has at least the total degree of the omitted cumulant, including the terms
with lower-order cumulants multiplying derivative remainders.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- Dropping factorial denominators gives a positive polynomial envelope for
the two-coordinate Taylor error. -/
theorem bivariateTaylorError_le_polynomial (L : ℕ × ℕ) (C x y z : ℝ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hx : |x| ≤ z) (hy : |y| ≤ z) :
    bivariateTaylorError L C x y ≤
      C * (z ^ (L.1+1) + ∑ n ∈ Finset.range (L.1+1), z ^ (n+L.2+1)) := by
  have hfac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp (n : ℕ) : |x| ^ n / (n.factorial : ℝ) ≤ z ^ n :=
    (div_le_self (pow_nonneg (abs_nonneg _) _) (hfac n)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hq : C * |y| ^ (L.2+1) / (L.2.factorial : ℝ) ≤ C * z ^ (L.2+1) :=
    (div_le_self (mul_nonneg hC (pow_nonneg (abs_nonneg _) _)) (hfac L.2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) hC)
  unfold bivariateTaylorError
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · exact (div_le_self (mul_nonneg hC (pow_nonneg (abs_nonneg _) _)) (hfac L.1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) hC)
  · apply Finset.sum_le_sum
    intro n hn
    calc
      (|x| ^ n / (n.factorial : ℝ)) *
          (C * |y| ^ (L.2+1) / (L.2.factorial : ℝ)) ≤
          z ^ n * (C * z ^ (L.2+1)) :=
        mul_le_mul (hp n) hq (by positivity) (pow_nonneg hz _)
      _ = C * z ^ (n+L.2+1) := by rw [show n+L.2+1=n+(L.2+1) by omega, pow_add]; ring

/-- Multiplication by the distinguished entry increases the total degree by
one; the lemma is stated for any nonnegative integer weight degree. -/
theorem weighted_bivariateTaylorError_le (L : ℕ × ℕ) (d : ℕ) (C x y z : ℝ)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hx : |x| ≤ z) (hy : |y| ≤ z) :
    z ^ d * bivariateTaylorError L C x y ≤
      C * (z ^ (L.1+1+d) + ∑ n ∈ Finset.range (L.1+1), z ^ (n+L.2+1+d)) := by
  apply (mul_le_mul_of_nonneg_left
    (bivariateTaylorError_le_polynomial L C x y z hC hz hx hy) (pow_nonneg hz d)).trans_eq
  simp only [pow_add, mul_add, Finset.mul_sum, Finset.sum_mul]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The positive Taylor error can be used as an integrable domination function. -/
theorem bivariateTaylorError_nonneg (L : ℕ × ℕ) (C x y : ℝ) (hC : 0 ≤ C) :
    0 ≤ bivariateTaylorError L C x y := by
  unfold bivariateTaylorError
  positivity

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- An integrated two-coordinate Taylor error carries the minimum discarded
coordinate degree. After multiplication by its cumulant coefficient this gives
total degree `L+2` in the smooth expansion. -/
theorem integral_weighted_bivariateTaylorError_le (L : ℕ × ℕ) (d : ℕ)
    (C r M : ℝ) (X Y Z : Ω → ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hZ : ∀ ω, 0 ≤ Z ω) (hX : ∀ ω, |X ω| ≤ Z ω) (hY : ∀ ω, |Y ω| ≤ Z ω)
    (hi : ∀ q, q ≤ L.1+L.2+d+1 → Integrable (fun ω => Z ω ^ q) μ)
    (hm : ∀ q, q ≤ L.1+L.2+d+1 → (∫ ω, Z ω ^ q ∂μ) ≤ r ^ q * M) :
    (∫ ω, Z ω ^ d * bivariateTaylorError L C (X ω) (Y ω) ∂μ) ≤
      C * r ^ (min L.1 L.2+1+d) * M * (L.1+2) := by
  let q₀ := min L.1 L.2+1+d
  have hie : Integrable
      (fun ω => C * (Z ω ^ (L.1+1+d) +
        ∑ n ∈ Finset.range (L.1+1), Z ω ^ (n+L.2+1+d))) μ := by
    apply Integrable.const_mul
    apply Integrable.add
    · exact hi _ (by omega)
    · apply integrable_finset_sum
      intro n hn
      exact hi _ (by have := Finset.mem_range.mp hn; omega)
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω =>
    mul_nonneg (pow_nonneg (hZ ω) _) (bivariateTaylorError_nonneg _ _ _ _ hC))) hie
    (Filter.Eventually.of_forall (fun ω => weighted_bivariateTaylorError_le L d C
      (X ω) (Y ω) (Z ω) hC (hZ ω) (hX ω) (hY ω)))).trans
  rw [integral_const_mul, integral_add (hi _ (by omega))
    (integrable_finset_sum _ (fun n hn => hi _ (by have := Finset.mem_range.mp hn; omega))),
    integral_finset_sum _ (fun n hn => hi _ (by have := Finset.mem_range.mp hn; omega))]
  have hb (q : ℕ) (hq : q ≤ L.1+L.2+d+1) (hl : q₀ ≤ q) :
      (∫ ω, Z ω ^ q ∂μ) ≤ r ^ q₀ * M :=
    (hm q hq).trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hl) hM)
  calc
    C * ((∫ ω, Z ω ^ (L.1+1+d) ∂μ) +
        ∑ n ∈ Finset.range (L.1+1), ∫ ω, Z ω ^ (n+L.2+1+d) ∂μ) ≤
        C * (r ^ q₀ * M + ∑ _n ∈ Finset.range (L.1+1), r ^ q₀ * M) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add
      · exact hb _ (by omega) (by dsimp [q₀]; omega)
      · apply Finset.sum_le_sum
        intro n hn
        exact hb _ (by have := Finset.mem_range.mp hn; omega) (by dsimp [q₀]; omega)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; dsimp [q₀]; ring

/-- Integrability of the Taylor domination function follows from the same
finite collection of ordinary moments used in its expectation bound. -/
theorem integrable_weighted_bivariateTaylorError (L : ℕ × ℕ) (d : ℕ)
    (C : ℝ) (X Y Z : Ω → ℝ) (hC : 0 ≤ C)
    (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hZ : ∀ ω, 0 ≤ Z ω) (hX : ∀ ω, |X ω| ≤ Z ω) (hY : ∀ ω, |Y ω| ≤ Z ω)
    (hi : ∀ q, q ≤ L.1+L.2+d+1 → Integrable (fun ω => Z ω ^ q) μ) :
    Integrable (fun ω => Z ω ^ d * bivariateTaylorError L C (X ω) (Y ω)) μ := by
  have hie : Integrable
      (fun ω => C * (Z ω ^ (L.1+1+d) +
        ∑ n ∈ Finset.range (L.1+1), Z ω ^ (n+L.2+1+d))) μ := by
    apply Integrable.const_mul
    apply Integrable.add
    · exact hi _ (by omega)
    · apply integrable_finset_sum
      intro n hn
      exact hi _ (by have := Finset.mem_range.mp hn; omega)
  apply hie.mono'
  · apply Measurable.aestronglyMeasurable
    unfold bivariateTaylorError
    fun_prop
  · apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hZ ω) _)
      (bivariateTaylorError_nonneg _ _ _ _ hC))]
    exact weighted_bivariateTaylorError_le L d C (X ω) (Y ω) (Z ω) hC (hZ ω) (hX ω) (hY ω)


end Moments
/-- Combining the lower-cumulant derivative remainders and the discarded
higher cumulants preserves the total entry degree `L+2`. -/
theorem cumulant_remainder_power_bound (L : ℕ) (C r M A₀ R : ℝ)
    (K : (ℕ × ℕ) → ℂ) (A B : (ℕ × ℕ) → ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hB : ∀ q ∈ cumulantRectangle (L,L), 0 ≤ B q)
    (hK : ∀ q ∈ cumulantRectangle (L,L), ‖K q‖ ≤ r ^ (q.1+q.2+1) * B q)
    (hA₀ : A₀ ≤ C * r ^ (L+2) * M * (L+2))
    (hA : ∀ q ∈ cumulantRectangle (L,L),
      A q ≤ C * r ^ (min (L-q.1) (L-q.2)+1) * M * ((L-q.1+2 : ℕ) : ℝ))
    (hR : R ≤ (A₀ + ∑ q ∈ cumulantRectangle (L,L), ‖K q‖ * A q) +
      ∑ q ∈ cumulantHigherOrders L, ‖K q‖ * C) :
    R ≤ C * r ^ (L+2) *
      (M * (L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
        ∑ q ∈ cumulantHigherOrders L, B q) := by
  have hterm : ∀ q ∈ cumulantRectangle (L,L),
      ‖K q‖ * A q ≤ C * r ^ (L+2) * M * (L+2) * B q := by
    intro q hq
    have hq' := (mem_cumulantRectangle (L,L) q).mp hq
    have hn : L+2 ≤ (q.1+q.2+1)+(min (L-q.1) (L-q.2)+1) := by omega
    have hpow := pow_le_pow_of_le_one hr hr1 hn
    calc
      ‖K q‖ * A q ≤ ‖K q‖ * (C * r ^ (min (L-q.1) (L-q.2)+1) * M * ((L-q.1+2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA q hq) (norm_nonneg _)
      _ ≤ (r ^ (q.1+q.2+1) * B q) *
          (C * r ^ (min (L-q.1) (L-q.2)+1) * M * ((L-q.1+2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (hK q hq) (by positivity)
      _ = (C * r ^ ((q.1+q.2+1)+(min (L-q.1) (L-q.2)+1))) * M * ((L-q.1+2 : ℕ) : ℝ) * B q := by
        rw [pow_add]
        ring
      _ ≤ (C * r ^ (L+2)) * M * (L+2) * B q := by
        gcongr
        · exact hB q hq
        · exact_mod_cast Nat.add_le_add_right (Nat.sub_le L q.1) 2
  have htail : ∀ q ∈ cumulantHigherOrders L,
      ‖K q‖ * C ≤ C * r ^ (L+2) * B q := by
    intro q hq
    have hqr := (Finset.mem_filter.mp hq).1
    have hpow := pow_le_pow_of_le_one hr hr1 (higher_cumulant_order L q hq)
    calc
      ‖K q‖ * C ≤ (r ^ (q.1+q.2+1) * B q) * C :=
        mul_le_mul_of_nonneg_right (hK q hqr) hC
      _ ≤ (r ^ (L+2) * B q) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (hB q hqr)) hC
      _ = _ := by ring
  apply hR.trans
  calc
    (A₀ + ∑ q ∈ cumulantRectangle (L,L), ‖K q‖ * A q) +
        ∑ q ∈ cumulantHigherOrders L, ‖K q‖ * C ≤
        (C * r ^ (L+2) * M * (L+2) +
          ∑ q ∈ cumulantRectangle (L,L), C * r ^ (L+2) * M * (L+2) * B q) +
          ∑ q ∈ cumulantHigherOrders L, C * r ^ (L+2) * B q :=
      add_le_add (add_le_add hA₀ (Finset.sum_le_sum hterm)) (Finset.sum_le_sum htail)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- The actual total-order smooth expansion, with its complete error reduced
to one moment-scale power. The coordinates may be dependent. -/
theorem bivariate_smooth_cumulant_quantitative
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h₀ : Ω → ℂ) (X Y Z : Ω → ℝ) (F : BivariateSmoothJet)
    (L : ℕ) (C r M : ℝ) (B : (ℕ × ℕ) → ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (h₀m : Measurable h₀) (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hZ : ∀ ω, 0 ≤ Z ω) (h₀Z : ∀ ω, ‖h₀ ω‖ ≤ Z ω)
    (hXZ : ∀ ω, |X ω| ≤ Z ω) (hYZ : ∀ ω, |Y ω| ≤ Z ω)
    (hiZ : ∀ q, q ≤ 2*L+2 → Integrable (fun ω => Z ω ^ q) μ)
    (hmZ : ∀ q, q ≤ 2*L+2 → (∫ ω, Z ω ^ q ∂μ) ≤ r ^ q * M)
    (hi : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => (X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2) μ)
    (hid : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => h₀ ω * ((X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2)) μ)
    (hif : Integrable (fun ω => h₀ ω * F.value (0,0) (X ω) (Y ω)) μ)
    (hiF : ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun ω => F.value q (X ω) (Y ω)) μ)
    (hderiv : ∀ ω p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |X ω| → |t| ≤ |Y ω| → ‖F.value p s t‖ ≤ C)
    (hB : ∀ q ∈ cumulantRectangle (L,L), 0 ≤ B q)
    (hκ : ∀ q ∈ cumulantRectangle (L,L),
      ‖bivariateCumulant (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
        (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q‖ ≤
          r ^ (q.1+q.2+1) * B q) :
    let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
    ∃ R : ℂ,
      (∫ ω, h₀ ω * F.value (0,0) (X ω) (Y ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, K q * ∫ ω, F.value q (X ω) (Y ω) ∂μ) + R ∧
      ‖R‖ ≤ C * r ^ (L+2) *
        (M * (L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
          ∑ q ∈ cumulantHigherOrders L, B q) := by
  dsimp only
  let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
  have hiT (a b d : ℕ) (habd : a+b+d+1 ≤ 2*L+2) :
      Integrable (fun ω => Z ω ^ d * bivariateTaylorError (a,b) C (X ω) (Y ω)) μ :=
    integrable_weighted_bivariateTaylorError μ (a,b) d C X Y Z hC hXm hYm hZm hZ hXZ hYZ
      (fun q hq => hiZ q (hq.trans habd))
  have hbT (a b d : ℕ) (habd : a+b+d+1 ≤ 2*L+2) :
      (∫ ω, Z ω ^ d * bivariateTaylorError (a,b) C (X ω) (Y ω) ∂μ) ≤
        C * r ^ (min a b+1+d) * M * (a+2) :=
    integral_weighted_bivariateTaylorError_le μ (a,b) d C r M X Y Z hC hr hr1 hM hZ hXZ hYZ
      (fun q hq => hiZ q (hq.trans habd)) (fun q hq => hmZ q (hq.trans habd))
  have hiA : Integrable (fun ω => ‖h₀ ω‖ * bivariateTaylorError (L,L) C (X ω) (Y ω)) μ := by
    apply (hiT L L 1 (by omega)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold bivariateTaylorError
      fun_prop
    · apply Filter.Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (bivariateTaylorError_nonneg _ _ _ _ hC)), pow_one]
      exact mul_le_mul_of_nonneg_right (h₀Z ω) (bivariateTaylorError_nonneg _ _ _ _ hC)
  have hiB : ∀ q ∈ cumulantRectangle (L,L), Integrable
      (fun ω => bivariateTaylorError (L-q.1,L-q.2) C (X ω) (Y ω)) μ := by
    intro q hq
    simpa only [pow_zero, one_mul] using hiT (L-q.1) (L-q.2) 0 (by omega)
  obtain ⟨R,hR,hrem⟩ := bivariate_smooth_cumulant_total_order μ h₀ X Y F L (fun _ => C)
    hi hid hif hiF hderiv (integrable_const C) hiA hiB
  refine ⟨R,hR,?_⟩
  apply cumulant_remainder_power_bound L C r M
    (∫ ω, ‖h₀ ω‖ * bivariateTaylorError (L,L) C (X ω) (Y ω) ∂μ) ‖R‖ K
    (fun q => ∫ ω, bivariateTaylorError (L-q.1,L-q.2) C (X ω) (Y ω) ∂μ) B hC hr hr1 hM hB
  · intro q hq
    apply le_trans _ (hκ q hq)
    dsimp [K]
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    apply div_le_self (norm_nonneg _)
    have hfac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    nlinarith [hfac q.1, hfac q.2]
  · apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun ω =>
      mul_nonneg (norm_nonneg _) (bivariateTaylorError_nonneg _ _ _ _ hC)))
      (hiT L L 1 (by omega)) (Filter.Eventually.of_forall (fun ω => ?_))).trans
    · simpa using hbT L L 1 (by omega)
    · simpa only [pow_one] using
        mul_le_mul_of_nonneg_right (h₀Z ω) (bivariateTaylorError_nonneg _ _ _ _ hC)
  · intro q hq
    simpa only [pow_zero, one_mul, Nat.add_zero, Nat.cast_add, Nat.cast_ofNat] using hbT (L-q.1) (L-q.2) 0 (by omega)
  · simpa only [integral_const, measureReal_univ_eq_one, one_smul] using hrem

/-- The Wigner entry scale lies in `[0,1]` in every positive matrix dimension. -/
theorem inverse_sqrt_entry_scale (N : ℕ) (hN : 0 < N) :
    0 ≤ (Real.sqrt N)⁻¹ ∧ (Real.sqrt N)⁻¹ ≤ 1 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1 : ℝ) ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt hN'
  exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀ hs⟩

/-- A fixed derivative-growth power is beaten by increasing the cumulant
truncation order; this identity keeps track of the exact exponent. -/
theorem polynomial_inverse_sqrt_power (N a D : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ a * (Real.sqrt N)⁻¹ ^ (2*(a+D+1)) = ((N : ℝ) ^ (D+1))⁻¹ := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N),
    show a+D+1=a+(D+1) by omega, inv_pow, pow_add]
  field_simp

/-- An entry remainder with a fixed polynomial derivative-growth exponent
is eventually smaller than every prescribed inverse power, after choosing a
sufficiently large truncation order. -/
theorem arbitrarily_small_entry_remainder (a D : ℕ) (A B : ℝ) (C R : ℕ → ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgrowth : ∀ N, 0 < N → C N ≤ A * (N : ℝ) ^ a)
    (hrem : ∀ N, 0 < N → R N ≤ C N * (Real.sqrt N)⁻¹ ^ (2*(a+D)+2) * B) :
    ∀ᶠ N : ℕ in Filter.atTop, R N ≤ ((N : ℝ) ^ D)⁻¹ := by
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, A*B ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop (A*B))
  filter_upwards [Filter.eventually_ge_atTop 1, hlarge] with N hN hlarge
  have hNpos : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNpos
  calc
    R N ≤ (A * (N : ℝ) ^ a) * (Real.sqrt N)⁻¹ ^ (2*(a+D)+2) * B :=
      (hrem N hNpos).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hgrowth N hNpos) (by positivity)) hB)
    _ = (A*B) * ((N : ℝ) ^ (D+1))⁻¹ := by
      rw [show 2*(a+D)+2=2*(a+D+1) by omega]
      have heq := polynomial_inverse_sqrt_power N a D hNpos
      calc
        (A * (N : ℝ) ^ a) * (Real.sqrt N)⁻¹ ^ (2*(a+D+1)) * B =
            A*B*((N : ℝ)^a*(Real.sqrt N)⁻¹^(2*(a+D+1))) := by ring
        _ = _ := by rw [heq]
    _ ≤ (N : ℝ) * ((N : ℝ) ^ (D+1))⁻¹ :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = ((N : ℝ) ^ D)⁻¹ := by rw [pow_succ]; field_simp; ring

/-- Nonnegativity of the finite moment polynomial controlling joint cumulants. -/
theorem bivariateCumulantMajorant_nonneg (M D : (ℕ × ℕ) → ℝ)
    (hM : ∀ p, 0 ≤ M p) (hD : ∀ p, 0 ≤ D p) (p : ℕ × ℕ) :
    0 ≤ bivariateCumulantMajorant M D p := by
  rw [bivariateCumulantMajorant]
  apply add_nonneg (hD p)
  apply Finset.sum_nonneg
  intro q hq
  split_ifs with hs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (bivariateCumulantMajorant_nonneg M D hM hD q)) (hM _)
  · exact le_rfl
termination_by p.1+p.2
decreasing_by exact hs.2.2

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- One dimension-independent budget for every moment needed at order `L`. -/
def entryMomentBudget (L : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (2*L+3), W.entryMomentConstant q

theorem entryMomentBudget_nonneg (L : ℕ) : 0 ≤ W.entryMomentBudget L :=
  Finset.sum_nonneg (fun q _ => W.entryMomentConstant_nonneg q)

theorem entryMomentConstant_le_budget (L q : ℕ) (hq : q ≤ 2*L+2) :
    W.entryMomentConstant q ≤ W.entryMomentBudget L := by
  apply Finset.single_le_sum (fun n _ => W.entryMomentConstant_nonneg n)
  exact Finset.mem_range.mpr (by omega)

/-- All moments needed for the entry remainder share a uniform scale and
one finite constant. -/
theorem entry_moment_le_budget (L q N : ℕ) (hq : q ≤ 2*L+2) (hN : 0 < N)
    (r : Fin k) (i j : Fin N) :
    (∫ ω, ‖W.X N r ω i j‖ ^ q ∂μ) ≤ (Real.sqrt N)⁻¹ ^ q * W.entryMomentBudget L :=
  (W.scaled_entry_moment_le q N hN r i j).trans
    (mul_le_mul_of_nonneg_left (W.entryMomentConstant_le_budget L q hq) (by positivity))

/-- The dimension-independent constant in the remainder estimate, explicitly
built from the Wigner moment constants. -/
def entryCumulantBudget (q : ℕ × ℕ) : ℝ :=
  bivariateCumulantMajorant (fun p => W.entryMomentConstant (p.1+p.2))
    (fun p => W.entryMomentConstant (p.1+p.2+1)) q

theorem entryCumulantBudget_nonneg (q : ℕ × ℕ) : 0 ≤ W.entryCumulantBudget q :=
  bivariateCumulantMajorant_nonneg _ _ (fun _p => W.entryMomentConstant_nonneg _)
    (fun _p => W.entryMomentConstant_nonneg _) q

def entryRemainderConstant (L : ℕ) : ℝ :=
  W.entryMomentBudget L * (L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), W.entryCumulantBudget q) +
    ∑ q ∈ cumulantHigherOrders L, W.entryCumulantBudget q

theorem entryRemainderConstant_nonneg (L : ℕ) : 0 ≤ W.entryRemainderConstant L := by
  unfold entryRemainderConstant
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (W.entryMomentBudget_nonneg L) (by positivity))
      (add_nonneg zero_le_one (Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q)))
  · exact Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q)

/-- Lemma 3.8 with an explicit dimension-independent constant, applied to
the actual pair of real coordinates of any Wigner matrix entry. -/
theorem smooth_coordinate_cumulant_quantitative [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (r : Fin k) (i j : Fin N) (c₀ c d : Bool)
    (F : BivariateSmoothJet) (L : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hif : Integrable (fun ω => W.complexEntryCoordinate c₀ N r i j ω *
      F.value (0,0) (entryCoordinate c (W.X N r ω i j))
        (entryCoordinate d (W.X N r ω i j))) μ)
    (hiF : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω =>
      F.value q (entryCoordinate c (W.X N r ω i j))
        (entryCoordinate d (W.X N r ω i j))) μ)
    (hderiv : ∀ ω p, p ∈ cumulantRectangle (L+1,L+1) → ∀ s t,
      |s| ≤ |entryCoordinate c (W.X N r ω i j)| →
      |t| ≤ |entryCoordinate d (W.X N r ω i j)| → ‖F.value p s t‖ ≤ C) :
    let K := fun q => bivariateCumulant
      (bivariateMoment μ (W.complexEntryCoordinate c N r i j)
        (W.complexEntryCoordinate d N r i j))
      (distinguishedBivariateMoment μ (W.complexEntryCoordinate c₀ N r i j)
        (W.complexEntryCoordinate c N r i j) (W.complexEntryCoordinate d N r i j)) q /
          ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
    ∃ R : ℂ,
      (∫ ω, W.complexEntryCoordinate c₀ N r i j ω *
        F.value (0,0) (entryCoordinate c (W.X N r ω i j))
          (entryCoordinate d (W.X N r ω i j)) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, K q * ∫ ω,
          F.value q (entryCoordinate c (W.X N r ω i j))
            (entryCoordinate d (W.X N r ω i j)) ∂μ) + R ∧
      ‖R‖ ≤ C * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L := by
  apply bivariate_smooth_cumulant_quantitative μ (W.complexEntryCoordinate c₀ N r i j)
    (fun ω => entryCoordinate c (W.X N r ω i j))
    (fun ω => entryCoordinate d (W.X N r ω i j))
    (fun ω => ‖W.X N r ω i j‖) F L C (Real.sqrt N)⁻¹ (W.entryMomentBudget L)
    W.entryCumulantBudget hC (inverse_sqrt_entry_scale N hN).1
    (inverse_sqrt_entry_scale N hN).2 (W.entryMomentBudget_nonneg L)
    (W.complexEntryCoordinate_measurable c₀ N r i j)
    ((measurable_entryCoordinate c).comp (W.measurable_entry N r i j))
    ((measurable_entryCoordinate d).comp (W.measurable_entry N r i j))
    (W.measurable_entry N r i j).norm (fun _ => norm_nonneg _)
  · exact fun ω => norm_entryCoordinate_le c₀ _
  · intro ω
    simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_entryCoordinate_le c _
  · intro ω
    simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_entryCoordinate_le d _
  · exact fun q _ => W.moment_integrable N r i j q
  · exact fun q hq => W.entry_moment_le_budget L q N hq hN r i j
  · exact fun q _ => W.bivariate_coordinate_integrable q c d N r i j
  · exact fun q _ => W.distinguished_bivariate_coordinate_integrable q c₀ c d N r i j
  · exact hif
  · exact hiF
  · exact hderiv
  · exact fun q _ => W.entryCumulantBudget_nonneg q
  · exact fun q _ => W.bivariate_coordinate_cumulant_bound q c₀ c d N hN r i j

/-- The proved entry bound beats every prescribed polynomial order. The
truncation order is chosen explicitly from the derivative-growth exponent. -/
theorem coordinate_remainder_arbitrarily_small (a D : ℕ) (A : ℝ) (C : ℕ → ℝ)
    (R : ℕ → ℂ) (hA : 0 ≤ A)
    (hgrowth : ∀ N, 0 < N → C N ≤ A * (N : ℝ) ^ a)
    (hrem : ∀ N, 0 < N → ‖R N‖ ≤
      C N * (Real.sqrt N)⁻¹ ^ (2*(a+D)+2) * W.entryRemainderConstant (2*(a+D))) :
    ∀ᶠ N : ℕ in Filter.atTop, ‖R N‖ ≤ ((N : ℝ) ^ D)⁻¹ :=
  arbitrarily_small_entry_remainder a D A (W.entryRemainderConstant (2*(a+D))) C
    (fun N => ‖R N‖) hA (W.entryRemainderConstant_nonneg _) hgrowth hrem

end WignerInput

end PolynomialWigner
