import PolynomialWigner.EntryRemainder
import PolynomialWigner.EntryConditioning
import PolynomialWigner.StochasticMoments

/-!
# Averaging entry remainders and removing exceptional events

The smooth expansion is first proved under the true one-entry marginal. Fubini
then averages its derivative majorant over the frozen entries. Exceptional sets
are removed in expectation, so no indicator is ever differentiated.
-/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Entry norm moments are integrable in the actual marginal distribution. -/
theorem marginal_entry_norm_pow_integrable (N q : ℕ) (a : EntryIndex k N) :
    Integrable (fun x : ℂ => ‖x‖ ^ q) (μ.map (fun ω => W.entryTuple N ω a)) := by
  apply (integrable_map_measure (measurable_norm.pow_const q).aestronglyMeasurable
    (W.measurable_entry N a.1 a.2.1.1 a.2.1.2).aemeasurable).mpr
  exact W.moment_integrable N a.1 a.2.1.1 a.2.1.2 q

/-- The same finite, dimension-independent moment budget controls the marginal. -/
theorem marginal_entry_norm_pow_le (L q N : ℕ) (hq : q ≤ 2*L+2)
    (hN : 0 < N) (a : EntryIndex k N) :
    (∫ x : ℂ, ‖x‖ ^ q ∂μ.map (fun ω => W.entryTuple N ω a)) ≤
      (Real.sqrt N)⁻¹ ^ q * W.entryMomentBudget L := by
  change (∫ x : ℂ, ‖x‖ ^ q ∂μ.map (fun ω => W.X N a.1 ω a.2.1.1 a.2.1.2)) ≤ _
  rw [integral_map (W.measurable_entry N a.1 a.2.1.1 a.2.1.2).aemeasurable
    (measurable_norm.pow_const q).aestronglyMeasurable]
  exact W.entry_moment_le_budget L q N hq hN a.1 a.2.1.1 a.2.1.2

/-- The quantitative conditional cumulant expansion averaged over all other
entries. The exponent of the entry scale is independent of the random frozen
configuration; its only contribution is the expectation of the majorant. -/
theorem averaged_entry_cumulant_quantitative [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (a : EntryIndex k N) (c₀ : Bool) (L : ℕ)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (C : (OtherEntry a → ℂ) → ℝ)
    (hD : ∀ q ∈ cumulantRectangle (L,L), Measurable (D q))
    (hDi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => D q (W.entryTuple N ω)) μ)
    (hFi : Integrable (fun ω => (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) *
      D (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ y q x, (J y).value q x.re x.im = D q (replaceEntry a x y))
    (hC : ∀ y, 0 ≤ C y)
    (hderiv : ∀ y (x : ℂ) p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J y).value p s t‖ ≤ C y)
    (hCi : Integrable C (μ.map (entryRest (fun j ω => W.entryTuple N ω j) a))) :
    ∃ R : ℂ,
      (∫ ω, (entryCoordinate c₀ (W.entryTuple N ω a) : ℂ) * D (0,0) (W.entryTuple N ω) ∂μ) =
        (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
          ∫ ω, D q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ (∫ y, C y ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a)) *
        (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L := by
  let f := fun j ω => W.entryTuple N ω j
  have hf : ∀ j, Measurable (f j) :=
    fun j => W.measurable_entry N j.1 j.2.1.1 j.2.1.2
  let F := fun z : EntryIndex k N → ℂ => (entryCoordinate c₀ (z a) : ℂ) * D (0,0) z
  have hz : (0,0) ∈ cumulantRectangle (L,L) := by simp [mem_cumulantRectangle]
  have hFm : Measurable F :=
    ((Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀)).comp
      (measurable_pi_apply a)).mul (hD (0,0) hz)
  have hFae := frozen_entry_integrable_ae f a hf (W.independent_entries N) F hFm hFi
  have hDae : ∀ᵐ y ∂μ.map (entryRest f a), ∀ q ∈ cumulantRectangle (L,L),
      Integrable (fun x => D q (replaceEntry a x y)) (μ.map (f a)) := by
    apply ae_all_iff.mpr
    intro q
    apply ae_all_iff.mpr
    intro hq
    exact frozen_entry_integrable_ae f a hf (W.independent_entries N)
      (D q) (hD q hq) (hDi q hq)
  have hsub : ∀ q ∈ cumulantTotalOrders L, q ∈ cumulantRectangle (L,L) := by
    intro q hq
    exact (Finset.mem_filter.mp hq).1
  obtain ⟨R,hR,hb⟩ := integrate_frozen_entry_expansion (cumulantTotalOrders L)
    (W.entryCumulantCoefficient N a c₀) f a hf (W.independent_entries N) F D
    hFm (fun q hq => hD q (hsub q hq)) hFi (fun q hq => hDi q (hsub q hq))
    (fun y => C y * (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L)
    ((hCi.mul_const _).mul_const _) (by
      filter_upwards [hFae,hDae] with y hfy hdy
      letI := isProbabilityMeasure_map (μ := μ) (hf a).aemeasurable
      have hjf : Integrable (fun x : ℂ => (entryCoordinate c₀ x : ℂ) *
          (J y).value (0,0) x.re x.im) (μ.map (f a)) := by
        simpa only [hJ,F,replaceEntry_same] using hfy
      have hjD : ∀ q ∈ cumulantRectangle (L,L),
          Integrable (fun x : ℂ => (J y).value q x.re x.im) (μ.map (f a)) := by
        intro q hq
        simpa only [hJ] using hdy q hq
      obtain ⟨R,hR,hb⟩ := bivariate_smooth_cumulant_quantitative (μ.map (f a))
        (fun x => (entryCoordinate c₀ x : ℂ)) Complex.re Complex.im (fun x => ‖x‖)
        (J y) L (C y) (Real.sqrt N)⁻¹ (W.entryMomentBudget L) W.entryCumulantBudget
        (hC y) (inverse_sqrt_entry_scale N hN).1 (inverse_sqrt_entry_scale N hN).2
        (W.entryMomentBudget_nonneg L)
        (Complex.measurable_ofReal.comp (measurable_entryCoordinate c₀))
        Complex.continuous_re.measurable Complex.continuous_im.measurable measurable_norm
        (fun _ => norm_nonneg _) (fun x => norm_entryCoordinate_le c₀ x)
        Complex.abs_re_le_norm Complex.abs_im_le_norm
        (fun q _ => W.marginal_entry_norm_pow_integrable N q a)
        (fun q hq => W.marginal_entry_norm_pow_le L q N hq hN a)
        (fun q _ => W.marginal_bivariate_coordinate_integrable q false true N a)
        (fun q _ => W.marginal_distinguished_bivariate_coordinate_integrable q c₀ false true N a)
        hjf hjD (hderiv y) (fun q _ => W.entryCumulantBudget_nonneg q)
        (fun q _ => W.marginal_bivariate_coordinate_cumulant_bound q c₀ false true N hN a)
      have heq : (∫ x, F (replaceEntry a x y) ∂μ.map (f a)) -
          ∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
            ∫ x, D q (replaceEntry a x y) ∂μ.map (f a) = R := by
        simp only [hJ] at hR
        change (∫ x, (entryCoordinate c₀ x : ℂ) * D (0,0) (replaceEntry a x y) ∂μ.map (f a)) =
          (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a c₀ q *
            ∫ x, D q (replaceEntry a x y) ∂μ.map (f a)) + R at hR
        simpa only [F,replaceEntry_same] using
          (sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hR))
      rw [heq]
      exact hb)
  refine ⟨R,hR,?_⟩
  simpa only [integral_mul_const] using hb

end WignerInput
end PolynomialWigner
