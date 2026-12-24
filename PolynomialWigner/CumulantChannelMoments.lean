import PolynomialWigner.SpectralFamilyRemainder
import PolynomialWigner.HigherCumulants

/-! Polynomial moments and exceptional-event removal for actual cumulant channels. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The original entry tuple is itself a point of its compact Taylor box. -/
theorem norm_derivative_at_original_le_majorant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : (ℕ × ℕ) → (ι → ℂ) → ℂ) (hD : ∀ q, Continuous (D q))
    (a : ι) (L : ℕ) (q : ℕ × ℕ) (hq : q ∈ cumulantRectangle (L+1,L+1)) (z : ι → ℂ) :
    ‖D q z‖ ≤ entryJetMajorant D a L z := by
  have h := norm_le_entryDerivativeSup (D q) (hD q) a z (1,1)
    (by exact ⟨⟨by norm_num,le_rfl⟩,⟨by norm_num,le_rfl⟩⟩)
  have he : contractEntry a z (1,1) = z := by
    funext j
    by_cases h : j=a
    · subst j; simp [contractEntry]
    · simp [contractEntry,h]
  rw [he] at h
  exact h.trans (Finset.single_le_sum
    (fun p _ => entryDerivativeSup_nonneg (D p) (hD p) a z) hq)

/-- A pointwise random majorant is integrated only after the cumulant
identity. The exceptional integral remains explicit and no event is differentiated. -/
theorem norm_integral_le_good_majorant_add_exceptional {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (F : Ω → ℂ) (B : Ω → ℝ) (G : Set Ω)
    (hF : Integrable F μ) (hB : Integrable B μ) (hG : MeasurableSet G)
    (hBnonneg : ∀ ω, 0 ≤ B ω) (hgood : ∀ ω ∈ G, ‖F ω‖ ≤ B ω) :
    ‖∫ ω, F ω ∂μ‖ ≤ (∫ ω, B ω ∂μ) + ∫ ω in Gᶜ, ‖F ω‖ ∂μ := by
  apply (norm_integral_le_integral_norm _).trans
  rw [←integral_add_compl hG hF.norm]
  apply add_le_add_right
  apply (integral_mono_ae hF.norm.integrableOn hB.integrableOn ?_).trans
  · exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hBnonneg) hB
  · filter_upwards [ae_restrict_mem hG] with ω hω
    exact hgood ω hω

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The actual joint coordinate cumulant coefficient has its correct entry
scale, including the coordinate-factorial denominators. -/
theorem entryCumulantCoefficient_bound (N : ℕ) (hN : 0 < N) (a : EntryIndex k N)
    (b : Bool) (q : ℕ × ℕ) :
    ‖W.entryCumulantCoefficient N a b q‖ ≤
      (Real.sqrt N)⁻¹^(q.1+q.2+1)*W.entryCumulantBudget q := by
  apply le_trans _ (W.marginal_bivariate_coordinate_cumulant_bound q b false true N hN a)
  unfold entryCumulantCoefficient
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  apply div_le_self (norm_nonneg _)
  have hfac (n : ℕ) : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  nlinarith [hfac q.1,hfac q.2]

theorem entryCumulantCoefficient_le_budget (N : ℕ) (hN : 0 < N) (a : EntryIndex k N)
    (b : Bool) (q : ℕ × ℕ) : ‖W.entryCumulantCoefficient N a b q‖ ≤ W.entryCumulantBudget q := by
  apply (W.entryCumulantCoefficient_bound N hN a b q).trans
  exact mul_le_of_le_one_left (W.entryCumulantBudget_nonneg q)
    (pow_le_one₀ (inverse_sqrt_entry_scale N hN).1 (inverse_sqrt_entry_scale N hN).2)

/-- The full actual nonlinear-cumulant observable, before taking expectation. -/
def actualHigherCumulantTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (z : EntryIndex k N → ℂ) : ℂ :=
  ∑ v : EntryIndex k N × Bool, ∑ q ∈ cumulantNonlinearOrders L,
    W.entryCumulantCoefficient N v.1 v.2 q * actualEntryMomentDerivative P p hP T l m φ v q z

theorem continuous_actualHigherCumulantTuple {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k)
    (hP : P.Realizes p) (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d))
    (m L : ℕ) (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ) :
    Continuous (W.actualHigherCumulantTuple P p hP T l m L φ) := by
  apply continuous_finset_sum
  intro v _
  apply continuous_finset_sum
  intro q _
  exact continuous_const.mul (continuous_actualEntryMomentDerivative P p hP T l m φ v q)

/-- A canonical derivative majorant supplies a uniform polynomial bound for
the actual summed channel, absorbing the precise quadratic coordinate count. -/
theorem actualHigherCumulantTuple_polynomial_bound {d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (A : ℝ) (s : ℕ) (hA : 0 ≤ A) (hN : 0 < N)
    (hbound : ∀ v z, entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L z ≤
      A*((N : ℝ)*entryNormEnvelope z)^s) (z : EntryIndex k N → ℂ) :
    ‖W.actualHigherCumulantTuple P p hP T l m L φ z‖ ≤
      ((2*k : ℕ)* (∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantBudget q) * A)*
        ((N : ℝ)*entryNormEnvelope z)^(s+2) := by
  let B := ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantBudget q
  let R := (N : ℝ)*entryNormEnvelope z
  have hB : 0 ≤ B := Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q)
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (entryNormEnvelope_one_le z))
  have hNR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg _) (entryNormEnvelope_one_le z)
  have hd (v : EntryIndex k N × Bool) (q : ℕ × ℕ) (hq : q ∈ cumulantNonlinearOrders L) :
      ‖actualEntryMomentDerivative P p hP T l m φ v q z‖ ≤ A*R^s := by
    apply (norm_derivative_at_original_le_majorant _
      (fun q => continuous_actualEntryMomentDerivative P p hP T l m φ v q) v.1 L q _ z).trans
      (hbound v z)
    have hh := (Finset.mem_filter.mp hq).1
    simp only [cumulantTotalOrders,Finset.mem_filter,mem_cumulantRectangle] at hh
    rw [mem_cumulantRectangle]
    omega
  have hv (v : EntryIndex k N × Bool) :
      ‖∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N v.1 v.2 q *
        actualEntryMomentDerivative P p hP T l m φ v q z‖ ≤ B*(A*R^s) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantBudget q*(A*R^s) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [norm_mul]
        exact mul_le_mul (W.entryCumulantCoefficient_le_budget N hN v.1 v.2 q)
          (hd v q hq) (norm_nonneg _) (W.entryCumulantBudget_nonneg q)
      _ = _ := by rw [←Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (Fintype.card (EntryIndex k N × Bool) : ℝ)*(B*(A*R^s)) := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
        Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
    _ ≤ ((2*k*N^2 : ℕ) : ℝ)*(B*(A*R^s)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_entryCoordinates_le k N) (by positivity)
    _ = ((2*k : ℕ)*B*A)*(N : ℝ)^2*R^s := by push_cast; ring
    _ ≤ ((2*k : ℕ)*B*A)*R^2*R^s := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- The actual higher-cumulant channel has constants and a polynomial
exponent chosen before matrix size, also for moving spectral parameters. -/
theorem actualHigherCumulantTuple_uniform_growth {d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p)
    (T : ℕ → TwoResolventTraceData d) (l : ℕ → List (TwoResolventTraceData d)) (n m L : ℕ)
    (hlength : ∀ N, (l N).length = n)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ N, ∀ S ∈ T N::l N, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ N, 0 < N → ∀ S ∈ T N::l N, ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ s : ℕ, ∀ N, 0 < N → ∀ z,
      ‖W.actualHigherCumulantTuple P p hP (T N) (l N) m L (φ N) z‖ ≤
        A*((N : ℝ)*entryNormEnvelope z)^s := by
  let A₀ := actualMomentRoughConstant (d := d) K CB P₀ n m L *
    (max 1 C)^actualMomentRoughDegree n m L
  let s₀ := r*actualMomentRoughDegree n m L+2*m+2
  have hA₀ : 0 ≤ A₀ := mul_nonneg
    (actualMomentRoughConstant_nonneg K CB P₀ _ _ _ hK hCB hP₀) (pow_nonneg (by positivity) _)
  have hbudget : 0 ≤ ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantBudget q :=
    Finset.sum_nonneg (fun q _ => W.entryCumulantBudget_nonneg q)
  refine ⟨((2*k : ℕ)*(∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantBudget q)*A₀),
    by positivity,s₀+2,?_⟩
  intro N hN z
  apply W.actualHigherCumulantTuple_polynomial_bound P p hP (T N) (l N) m L (φ N)
    A₀ s₀ hA₀ hN _ z
  intro v z
  simpa only [hlength,A₀,s₀] using actualEntryMomentMajorant_uniform_bound_at P p hP
    (T N) (l N) m L (φ N) C K CB P₀ r hC hK hCB hP₀ hN hKentries
    (hB N) (hD N) (hφ N hN) (hrough N hN) v z

/-- Uniform envelope growth yields genuine polynomial second moments for a
complex channel. Neither integrability nor moment bounds are assumed. -/
theorem tuple_observable_second_moment [IsProbabilityMeasure μ]
    (F : ∀ N, (EntryIndex k N → ℂ) → ℂ) (hF : ∀ N, Measurable (F N))
    (A : ℝ) (s : ℕ) (_hA : 0 ≤ A)
    (hb : ∀ N, 0 < N → ∀ z, ‖F N z‖ ≤ A*((N : ℝ)*entryNormEnvelope z)^s) :
    ∀ N, 0 < N →
      Integrable (fun ω => ‖F N (W.entryTuple N ω)‖^2) μ ∧
      (∫ ω, ‖F N (W.entryTuple N ω)‖^2 ∂μ) ≤
        (A^2 * (((k : ℝ)+1)^(2*s)*(1+(k : ℝ)*W.entryMomentConstant (2*s)))) *
          (N : ℝ)^(2*(3*s+1)) := by
  intro N hN
  have hpoly (ω : Ω) : ‖F N (W.entryTuple N ω)‖^2 ≤
      (A^2*(N : ℝ)^(2*s))*W.entryEnvelope N ω^(2*s) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (hb N hN _) 2).trans_eq
    simp only [mul_pow,←pow_mul,entryEnvelope]
    rw [show s*2=2*s by omega]
    ring
  have hi := (W.integrable_entryEnvelope_pow N (2*s)).const_mul (A^2*(N : ℝ)^(2*s))
  have hmeas : Measurable (fun ω => ‖F N (W.entryTuple N ω)‖^2) :=
    ((hF N).comp (W.measurable_entryTuple N)).norm.pow_const 2
  constructor
  · apply hi.mono' hmeas.aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖F N (W.entryTuple N ω)‖)]
      exact hpoly ω)
  · apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) hi (ae_of_all _ hpoly)).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (W.integral_entryEnvelope_pow_le N (2*s) hN) (by positivity)).trans_eq
    rw [←mul_assoc,←mul_assoc,show 2*(3*s+1)=2*s+2*(2*s+1) by omega,pow_add]
    ring

/-- Polynomial growth of the actual tuple observable proves exceptional-event
removal with any prescribed inverse power, without an assumed moment bound. -/
theorem tuple_observable_good_event_expectation [IsProbabilityMeasure μ]
    (F : ∀ N, (EntryIndex k N → ℂ) → ℂ) (hF : ∀ N, Measurable (F N))
    (A : ℝ) (s D : ℕ) (hA : 0 ≤ A)
    (hb : ∀ N, 0 < N → ∀ z, ‖F N z‖ ≤ A*((N : ℝ)*entryNormEnvelope z)^s)
    (G : ℕ → Set Ω) (hG : ∀ N, MeasurableSet (G N))
    (htail : ∀ q : ℕ, ∀ᶠ N in atTop, μ (G N)ᶜ ≤ ENNReal.ofReal (((N : ℝ)^q)⁻¹))
    (B : ℕ → Ω → ℝ) (hB : ∀ N, 0 < N → Integrable (B N) μ)
    (hBnonneg : ∀ N ω, 0 ≤ B N ω)
    (hgood : ∀ N, 0 < N → ∀ ω ∈ G N, ‖F N (W.entryTuple N ω)‖ ≤ B N ω) :
    ∀ᶠ N in atTop,
      ‖∫ ω, F N (W.entryTuple N ω) ∂μ‖ ≤ (∫ ω, B N ω ∂μ) + ((N : ℝ)^D)⁻¹ := by
  have hm := W.tuple_observable_second_moment F hF A s hA hb
  have hmeas (N) : Measurable (fun ω => F N (W.entryTuple N ω)) :=
    (hF N).comp (W.measurable_entryTuple N)
  have hConst : 0 ≤ A^2*(((k : ℝ)+1)^(2*s)*(1+(k : ℝ)*W.entryMomentConstant (2*s))) := by
    have hc := W.entryMomentConstant_nonneg (2*s)
    positivity
  have hexc := exceptional_setIntegral_arbitrarily_small (fun N ω => F N (W.entryTuple N ω)) G
    (3*s+1) D _ hConst (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact ⟨hmeas N,hm N (by omega)⟩) htail
  filter_upwards [hexc,eventually_ge_atTop 1] with N hexcN hN
  have hNpos : 0 < N := by omega
  have hi := integrable_complex_of_integrable_norm_sq (hmeas N) (hm N hNpos).1
  exact (norm_integral_le_good_majorant_add_exceptional _ _ _ hi (hB N hNpos) (hG N)
    (hBnonneg N) (hgood N hNpos)).trans (add_le_add_left hexcN _)

/-- Moving the finite actual channel sum through expectation is justified by
the proved integrability of every genuine mixed derivative. -/
theorem integral_actualHigherCumulantTuple [IsProbabilityMeasure μ]
    {d N : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (T : TwoResolventTraceData d) (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (hrough : ∀ S ∈ T::l, ∀ b : Bool, NormPolynomialBound entryNormEnvelope
      (fun z : EntryIndex k N → ℂ =>
        (P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹)) :
    (∫ ω, W.actualHigherCumulantTuple P p hP T l m L φ (W.entryTuple N ω) ∂μ) =
      ∑ v : EntryIndex k N × Bool, ∑ q ∈ cumulantNonlinearOrders L,
        W.entryCumulantCoefficient N v.1 v.2 q *
          ∫ ω, actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω) ∂μ := by
  have hi (v : EntryIndex k N × Bool) (q : ℕ × ℕ) :
      Integrable (fun ω => W.entryCumulantCoefficient N v.1 v.2 q *
        actualEntryMomentDerivative P p hP T l m φ v q (W.entryTuple N ω)) μ :=
    (integrable_actualEntryMomentDerivative μ P p hP T l (W.entryTuple N) (W.measurable_entryTuple N)
      entryNormEnvelope entryNormEnvelope_one_le (W.integrable_entryEnvelope_pow N) hrough m φ v q).const_mul _
  unfold actualHigherCumulantTuple
  rw [integral_finset_sum _ (fun v _ => integrable_finset_sum _ (fun q _ => hi v q))]
  apply Finset.sum_congr rfl
  intro v _
  rw [integral_finset_sum _ (fun q _ => hi v q)]
  apply Finset.sum_congr rfl
  intro q _
  exact integral_const_mul _ _

end WignerInput
end PolynomialWigner
