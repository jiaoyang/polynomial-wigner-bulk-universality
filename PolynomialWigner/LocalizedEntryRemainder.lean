import PolynomialWigner.EntryExceptional

/-!
# Taylor remainders with exceptional configurations

A derivative majorant is polynomially bounded on a good event; on its
complement a possibly much larger second moment is sufficient. The good-event
exponent is uniform in the differentiation order, whereas the second-moment
constant and exponent on the exceptional set need not be.
-/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Filter
namespace PolynomialWigner
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Split a nonnegative weighted derivative majorant after differentiation.
The bad-event term only uses its second moment. -/
theorem integral_weight_le_good_moment_add_tail [IsProbabilityMeasure μ]
    (C Z : Ω → ℝ) (q : ℕ) (G : Set Ω) (C₀ M δ : ℝ)
    (hCm : Measurable C) (hZm : Measurable Z) (hG : MeasurableSet G)
    (hC : ∀ ω, 0 ≤ C ω) (hZ : ∀ ω, 0 ≤ Z ω) (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δ)
    (hiZ : Integrable (fun ω => Z ω ^ q) μ)
    (hi₂ : Integrable (fun ω => (C ω * Z ω ^ q)^2) μ)
    (hgood : ∀ ω ∈ G, C ω ≤ C₀)
    (hsecond : (∫ ω, (C ω * Z ω ^ q)^2 ∂μ) ≤ M)
    (hbad : μ Gᶜ ≤ ENNReal.ofReal δ) :
    (∫ ω, C ω * Z ω ^ q ∂μ) ≤ C₀ * (∫ ω, Z ω ^ q ∂μ) + Real.sqrt M * Real.sqrt δ := by
  have hmeas : Measurable (fun ω => C ω * Z ω ^ q) := hCm.mul (hZm.pow_const q)
  have hi : Integrable (fun ω => C ω * Z ω ^ q) μ :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hi₂)
  have htail : (∫ ω in Gᶜ, C ω * Z ω ^ q ∂μ) ≤ Real.sqrt M * Real.sqrt δ := by
    have hbR : μ.real Gᶜ ≤ δ := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal hδ] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    apply le_trans _ (mul_le_mul (Real.sqrt_le_sqrt hsecond) (Real.sqrt_le_sqrt hbR)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    simpa only [abs_of_nonneg (mul_nonneg (hC _) (pow_nonneg (hZ _) _))] using
      setIntegral_abs_le_sqrt_second_moment hmeas hi₂ Gᶜ
  have hgoodI : (∫ ω in G, C ω * Z ω ^ q ∂μ) ≤ C₀ * ∫ ω, Z ω ^ q ∂μ := by
    calc
      _ ≤ ∫ ω in G, C₀ * Z ω ^ q ∂μ := by
        apply setIntegral_mono_on hi.integrableOn (hiZ.const_mul C₀).integrableOn hG
        exact fun ω hω => mul_le_mul_of_nonneg_right (hgood ω hω) (pow_nonneg (hZ ω) _)
      _ ≤ ∫ ω, C₀ * Z ω ^ q ∂μ :=
        integral_mono_measure μ.restrict_le_self
          (ae_of_all _ (fun ω => mul_nonneg hC₀ (pow_nonneg (hZ ω) _))) (hiZ.const_mul C₀)
      _ = _ := integral_const_mul _ _
  rw [← integral_add_compl hG hi]
  exact add_le_add hgoodI htail

/-- The Taylor envelope inherits the good-event entry scale. Every exceptional
contribution is bounded by the same square-root probability factor. -/
theorem integral_Taylor_error_good_bad [IsProbabilityMeasure μ]
    (L : ℕ × ℕ) (d : ℕ) (C X Y Z : Ω → ℝ) (G : Set Ω)
    (C₀ r M H δ : ℝ) (hC : ∀ ω, 0 ≤ C ω) (hC₀ : 0 ≤ C₀)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hCm : Measurable C) (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z)
    (hG : MeasurableSet G) (hZ : ∀ ω, 0 ≤ Z ω)
    (hXZ : ∀ ω, |X ω| ≤ Z ω) (hYZ : ∀ ω, |Y ω| ≤ Z ω)
    (hiZ : ∀ q, q ≤ L.1+L.2+d+1 → Integrable (fun ω => Z ω ^ q) μ)
    (hmZ : ∀ q, q ≤ L.1+L.2+d+1 → (∫ ω, Z ω ^ q ∂μ) ≤ r ^ q * M)
    (hi₂ : ∀ q, q ≤ L.1+L.2+d+1 → Integrable (fun ω => (C ω * Z ω ^ q)^2) μ)
    (hm₂ : ∀ q, q ≤ L.1+L.2+d+1 → (∫ ω, (C ω * Z ω ^ q)^2 ∂μ) ≤ H)
    (hgood : ∀ ω ∈ G, C ω ≤ C₀) (hbad : μ Gᶜ ≤ ENNReal.ofReal δ) :
    Integrable (fun ω => Z ω ^ d * bivariateTaylorError L (C ω) (X ω) (Y ω)) μ ∧
    (∫ ω, Z ω ^ d * bivariateTaylorError L (C ω) (X ω) (Y ω) ∂μ) ≤
      C₀ * r ^ (min L.1 L.2+1+d) * M * (L.1+2) +
        (Real.sqrt H * Real.sqrt δ) * (L.1+2) := by
  have hi (q : ℕ) (hq : q ≤ L.1+L.2+d+1) : Integrable (fun ω => C ω * Z ω ^ q) μ :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((memLp_two_iff_integrable_sq (hCm.mul (hZm.pow_const q)).aestronglyMeasurable).mpr (hi₂ q hq))
  have hb (q : ℕ) (hq : q ≤ L.1+L.2+d+1) (hlo : min L.1 L.2+1+d ≤ q) :
      (∫ ω, C ω * Z ω ^ q ∂μ) ≤
        C₀ * r ^ (min L.1 L.2+1+d) * M + Real.sqrt H * Real.sqrt δ := by
    apply (integral_weight_le_good_moment_add_tail C Z q G C₀ H δ hCm hZm hG hC hZ
      hC₀ hδ (hiZ q hq) (hi₂ q hq) hgood (hm₂ q hq) hbad).trans
    apply add_le_add_right
    calc
      C₀ * (∫ ω, Z ω ^ q ∂μ) ≤ C₀ * (r ^ q * M) :=
        mul_le_mul_of_nonneg_left (hmZ q hq) hC₀
      _ ≤ C₀ * (r ^ (min L.1 L.2+1+d) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hlo) hM) hC₀
      _ = _ := by ring
  let envelope := fun ω => C ω * Z ω ^ (L.1+1+d) +
    ∑ n ∈ Finset.range (L.1+1), C ω * Z ω ^ (n+L.2+1+d)
  have hie : Integrable envelope μ := by
    apply Integrable.add (hi _ (by omega))
    apply integrable_finset_sum
    intro n hn
    exact hi _ (by have := Finset.mem_range.mp hn; omega)
  have hle : ∀ ω, Z ω ^ d * bivariateTaylorError L (C ω) (X ω) (Y ω) ≤ envelope ω := by
    intro ω
    simpa only [envelope,mul_add,Finset.mul_sum] using
      weighted_bivariateTaylorError_le L d (C ω) (X ω) (Y ω) (Z ω)
        (hC ω) (hZ ω) (hXZ ω) (hYZ ω)
  constructor
  · apply hie.mono'
    · apply Measurable.aestronglyMeasurable
      unfold bivariateTaylorError
      fun_prop
    · apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (hZ ω) _)
        (bivariateTaylorError_nonneg _ _ _ _ (hC ω)))]
      exact hle ω
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun ω =>
      mul_nonneg (pow_nonneg (hZ ω) _) (bivariateTaylorError_nonneg _ _ _ _ (hC ω)))) hie
        (ae_of_all _ hle)).trans
    change (∫ ω, C ω * Z ω ^ (L.1+1+d) +
      ∑ n ∈ Finset.range (L.1+1), C ω * Z ω ^ (n+L.2+1+d) ∂μ) ≤ _
    rw [integral_add (hi _ (by omega))
      (integrable_finset_sum _ (fun n hn => hi _ (by have := Finset.mem_range.mp hn; omega))),
      integral_finset_sum _ (fun n hn => hi _ (by have := Finset.mem_range.mp hn; omega))]
    calc
      _ ≤ (C₀ * r ^ (min L.1 L.2+1+d) * M + Real.sqrt H * Real.sqrt δ) +
          ∑ _n ∈ Finset.range (L.1+1),
            (C₀ * r ^ (min L.1 L.2+1+d) * M + Real.sqrt H * Real.sqrt δ) := by
        apply add_le_add (hb _ (by omega) (by omega))
        apply Finset.sum_le_sum
        intro n hn
        exact hb _ (by have := Finset.mem_range.mp hn; omega) (by omega)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Separating the good Taylor error from its exceptional-event contribution
preserves the sharp entry power for the former. -/
theorem cumulant_remainder_good_bad_bound (L : ℕ) (C r M E A₀ I R : ℝ)
    (K : (ℕ × ℕ) → ℂ) (A B : (ℕ × ℕ) → ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hB : ∀ q ∈ cumulantRectangle (L,L), 0 ≤ B q)
    (hK : ∀ q ∈ cumulantRectangle (L,L), ‖K q‖ ≤ r ^ (q.1+q.2+1) * B q)
    (hA₀ : A₀ ≤ C * r ^ (L+2) * M * (L+2) + E*(L+2))
    (hA : ∀ q ∈ cumulantRectangle (L,L), A q ≤
      C * r ^ (min (L-q.1) (L-q.2)+1) * M * ((L-q.1+2 : ℕ) : ℝ) + E*((L-q.1+2 : ℕ) : ℝ))
    (hI : I ≤ C+E)
    (hR : R ≤ (A₀ + ∑ q ∈ cumulantRectangle (L,L), ‖K q‖ * A q) +
      ∑ q ∈ cumulantHigherOrders L, ‖K q‖ * I) :
    R ≤ C * r ^ (L+2) *
        (M * (L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
          ∑ q ∈ cumulantHigherOrders L, B q) +
      E * ((L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
          ∑ q ∈ cumulantHigherOrders L, B q) := by
  let A' := fun q : ℕ × ℕ =>
    C * r ^ (min (L-q.1) (L-q.2)+1) * M * ((L-q.1+2 : ℕ) : ℝ)
  let A₀' := C*r^(L+2)*M*(L+2)
  let R' := (A₀' + ∑ q ∈ cumulantRectangle (L,L), ‖K q‖*A' q) +
    ∑ q ∈ cumulantHigherOrders L, ‖K q‖*C
  have hmain := cumulant_remainder_power_bound L C r M A₀' R' K A' B hC hr hr1 hM hB hK
    le_rfl (fun _ _ => le_rfl) le_rfl
  have hK' (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (L,L)) : ‖K q‖ ≤ B q := by
    exact (hK q hq).trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1) (hB q hq)).trans_eq (one_mul _))
  have hterms : ∀ q ∈ cumulantRectangle (L,L),
      ‖K q‖ * A q ≤ ‖K q‖ * A' q + E*(L+2)*B q := by
    intro q hq
    calc
      ‖K q‖*A q ≤ ‖K q‖*(A' q + E*((L-q.1+2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (hA q hq) (norm_nonneg _)
      _ = ‖K q‖*A' q + E*((L-q.1+2 : ℕ) : ℝ)*‖K q‖ := by ring
      _ ≤ _ := by
        apply add_le_add_left
        gcongr
        · exact_mod_cast Nat.add_le_add_right (Nat.sub_le L q.1) 2
        · exact hK' q hq
  have htail : ∀ q ∈ cumulantHigherOrders L,
      ‖K q‖*I ≤ ‖K q‖*C + E*B q := by
    intro q hq
    calc
      ‖K q‖*I ≤ ‖K q‖*(C+E) := mul_le_mul_of_nonneg_left hI (norm_nonneg _)
      _ = ‖K q‖*C + E*‖K q‖ := by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (hK' q (Finset.mem_filter.mp hq).1) hE) _
  apply (hR.trans (add_le_add (add_le_add hA₀ (Finset.sum_le_sum hterms))
    (Finset.sum_le_sum htail))).trans
  calc
    _ = R' + E*((L+2)*(1+∑ q ∈ cumulantRectangle (L,L), B q)+
        ∑ q ∈ cumulantHigherOrders L, B q) := by
      dsimp [R',A₀']
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      ring
    _ ≤ _ := add_le_add_right hmain _

/-- The genuine correlated-block smooth expansion with quantitative good-
event and exceptional-event errors. Only the good-event derivative exponent
must be uniform in the differentiation order. -/
theorem bivariate_smooth_cumulant_localized [IsProbabilityMeasure μ]
    (h₀ : Ω → ℂ) (C X Y Z : Ω → ℝ) (F : BivariateSmoothJet) (G : Set Ω)
    (L : ℕ) (C₀ r M H δ : ℝ) (B : (ℕ × ℕ) → ℝ)
    (hC : ∀ ω, 0 ≤ C ω) (hC₀ : 0 ≤ C₀) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (h₀m : Measurable h₀) (hCm : Measurable C)
    (hXm : Measurable X) (hYm : Measurable Y) (hZm : Measurable Z) (hG : MeasurableSet G)
    (hZ : ∀ ω, 0 ≤ Z ω) (h₀Z : ∀ ω, ‖h₀ ω‖ ≤ Z ω)
    (hXZ : ∀ ω, |X ω| ≤ Z ω) (hYZ : ∀ ω, |Y ω| ≤ Z ω)
    (hiZ : ∀ q, q ≤ 2*L+2 → Integrable (fun ω => Z ω ^ q) μ)
    (hmZ : ∀ q, q ≤ 2*L+2 → (∫ ω, Z ω ^ q ∂μ) ≤ r ^ q * M)
    (hi₂ : ∀ q, q ≤ 2*L+2 → Integrable (fun ω => (C ω * Z ω ^ q)^2) μ)
    (hm₂ : ∀ q, q ≤ 2*L+2 → (∫ ω, (C ω * Z ω ^ q)^2 ∂μ) ≤ H)
    (hgood : ∀ ω ∈ G, C ω ≤ C₀) (hbad : μ Gᶜ ≤ ENNReal.ofReal δ)
    (hi : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => (X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2) μ)
    (hid : ∀ p ∈ cumulantRectangle (L,L),
      Integrable (fun ω => h₀ ω * ((X ω : ℂ) ^ p.1 * (Y ω : ℂ) ^ p.2)) μ)
    (hif : Integrable (fun ω => h₀ ω * F.value (0,0) (X ω) (Y ω)) μ)
    (hiF : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => F.value q (X ω) (Y ω)) μ)
    (hderiv : ∀ ω p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |X ω| → |t| ≤ |Y ω| → ‖F.value p s t‖ ≤ C ω)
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
      ‖R‖ ≤ C₀ * r ^ (L+2) *
        (M * (L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
          ∑ q ∈ cumulantHigherOrders L, B q) +
        (Real.sqrt H * Real.sqrt δ) *
          ((L+2) * (1 + ∑ q ∈ cumulantRectangle (L,L), B q) +
            ∑ q ∈ cumulantHigherOrders L, B q) := by
  dsimp only
  let K := fun q => bivariateCumulant
      (bivariateMoment μ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ)))
      (distinguishedBivariateMoment μ h₀ (fun ω => (X ω : ℂ)) (fun ω => (Y ω : ℂ))) q /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ))
  have hT (a b d : ℕ) (habd : a+b+d+1 ≤ 2*L+2) :=
    integral_Taylor_error_good_bad (μ := μ) (a,b) d C X Y Z G C₀ r M H δ hC hC₀ hr hr1 hM hδ
      hCm hXm hYm hZm hG hZ hXZ hYZ
      (fun q hq => hiZ q (hq.trans habd)) (fun q hq => hmZ q (hq.trans habd))
      (fun q hq => hi₂ q (hq.trans habd)) (fun q hq => hm₂ q (hq.trans habd)) hgood hbad
  have hiC : Integrable C μ := by
    have hiC₂ : Integrable (fun ω => C ω ^ 2) μ := by simpa using hi₂ 0 (by omega)
    exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      ((memLp_two_iff_integrable_sq hCm.aestronglyMeasurable).mpr hiC₂)
  have hiA : Integrable (fun ω => ‖h₀ ω‖ * bivariateTaylorError (L,L) (C ω) (X ω) (Y ω)) μ := by
    apply (hT L L 1 (by omega)).1.mono'
    · apply Measurable.aestronglyMeasurable
      unfold bivariateTaylorError
      fun_prop
    · apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (bivariateTaylorError_nonneg _ _ _ _ (hC ω))),pow_one]
      exact mul_le_mul_of_nonneg_right (h₀Z ω) (bivariateTaylorError_nonneg _ _ _ _ (hC ω))
  have hiB : ∀ q ∈ cumulantRectangle (L,L), Integrable
      (fun ω => bivariateTaylorError (L-q.1,L-q.2) (C ω) (X ω) (Y ω)) μ := by
    intro q hq
    simpa only [pow_zero,one_mul] using (hT (L-q.1) (L-q.2) 0 (by omega)).1
  obtain ⟨R,hR,hrem⟩ := bivariate_smooth_cumulant_total_order μ h₀ X Y F L C
    hi hid hif hiF hderiv hiC hiA hiB
  refine ⟨R,hR,?_⟩
  apply cumulant_remainder_good_bad_bound L C₀ r M (Real.sqrt H*Real.sqrt δ)
    (∫ ω, ‖h₀ ω‖ * bivariateTaylorError (L,L) (C ω) (X ω) (Y ω) ∂μ)
    (∫ ω, C ω ∂μ) ‖R‖ K
    (fun q => ∫ ω, bivariateTaylorError (L-q.1,L-q.2) (C ω) (X ω) (Y ω) ∂μ) B
    hC₀ hr hr1 hM (by positivity) hB
  · intro q hq
    apply le_trans _ (hκ q hq)
    dsimp [K]
    rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    apply div_le_self (norm_nonneg _)
    have hfac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    nlinarith [hfac q.1,hfac q.2]
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun ω =>
      mul_nonneg (norm_nonneg _) (bivariateTaylorError_nonneg _ _ _ _ (hC ω))))
      (hT L L 1 (by omega)).1 (ae_of_all _ (fun ω => ?_))).trans
    · simpa using (hT L L 1 (by omega)).2
    · simpa only [pow_one] using
        mul_le_mul_of_nonneg_right (h₀Z ω) (bivariateTaylorError_nonneg _ _ _ _ (hC ω))
  · intro q hq
    simpa only [pow_zero,one_mul,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat] using
      (hT (L-q.1) (L-q.2) 0 (by omega)).2
  · simpa only [pow_zero,mul_one,integral_const,measureReal_univ_eq_one,one_smul] using
      integral_weight_le_good_moment_add_tail C Z 0 G C₀ H δ hCm hZm hG hC hZ hC₀ hδ
        (hiZ 0 (by omega)) (hi₂ 0 (by omega)) hgood (hm₂ 0 (by omega)) hbad
  · exact hrem

end PolynomialWigner
