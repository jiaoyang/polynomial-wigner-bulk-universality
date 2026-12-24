import PolynomialWigner.CumulantDysonAssembly
import PolynomialWigner.EntryCumulantLeading
import PolynomialWigner.AveragedEntryRemainder

/-!
# The integrated entry cumulant identity for the actual Wigner pencil

The conditional smooth formula, exact coefficient normalization, and matrix
coordinate reconstruction are combined here. The second cumulant that
hits the two-resolvent word cancels the covariance correction, leaving only
its action on the scalar moment test, higher cumulants, and a quantified
Taylor remainder.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- In the actual scalar-coordinate expansion only the matching first
coordinate derivative survives. This includes both symmetry classes and
the non-universal real diagonal variance. -/
theorem entryCumulant_extract_matching (N : ℕ) (hN : 0 < N)
    (a : EntryIndex k N) (b : Bool) (L : ℕ) (hL : 1 ≤ L)
    (V : (ℕ × ℕ) → ℂ) :
    (∑ q ∈ cumulantTotalOrders L, W.entryCumulantCoefficient N a b q * V q) =
      W.entryCoordinateVariance N (a,b) * V (if b then (0,1) else (1,0)) +
      ∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N a b q * V q := by
  rw [W.entryCumulant_extract_leading N a b L hL V]
  have hc := W.entryCumulantCoefficient_crossed N hN a b
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hc ⊢
  · simp only [hc,zero_mul,add_zero,entryCoordinateVariance,Bool.false_eq_true,if_false]
  · simp only [hc,zero_mul,zero_add,entryCoordinateVariance,if_true]

/-- The proven conditional expansion with its actual second-cumulant
coefficient and its actual higher-cumulant orders separated. -/
theorem averaged_entry_cumulant_leading [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 0 < N) (a : EntryIndex k N) (b : Bool)
    (L : ℕ) (hL : 1 ≤ L)
    (D : (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (OtherEntry a → ℂ) → BivariateSmoothJet)
    (C : (OtherEntry a → ℂ) → ℝ)
    (hD : ∀ q ∈ cumulantRectangle (L,L), Measurable (D q))
    (hDi : ∀ q ∈ cumulantRectangle (L,L), Integrable (fun ω => D q (W.entryTuple N ω)) μ)
    (hFi : Integrable (fun ω => (entryCoordinate b (W.entryTuple N ω a) : ℂ) *
      D (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ y q x, (J y).value q x.re x.im = D q (replaceEntry a x y))
    (hC : ∀ y, 0 ≤ C y)
    (hderiv : ∀ y (x : ℂ) p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J y).value p s t‖ ≤ C y)
    (hCi : Integrable C (μ.map (entryRest (fun j ω => W.entryTuple N ω j) a))) :
    ∃ R : ℂ,
      (∫ ω, (entryCoordinate b (W.entryTuple N ω a) : ℂ) * D (0,0) (W.entryTuple N ω) ∂μ) =
        W.entryCoordinateVariance N (a,b) *
          (∫ ω, D (if b then (0,1) else (1,0)) (W.entryTuple N ω) ∂μ) +
        (∑ q ∈ cumulantNonlinearOrders L, W.entryCumulantCoefficient N a b q *
          ∫ ω, D q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ (∫ y, C y ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) a)) *
        (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L := by
  obtain ⟨R,hR,hb⟩ := W.averaged_entry_cumulant_quantitative N hN a b L D J C
    hD hDi hFi hJ hC hderiv hCi
  refine ⟨R,?_,hb⟩
  rw [W.entryCumulant_extract_matching N hN a b L hL] at hR
  exact hR

/-- The genuine averaged cumulant expansion of the random-pencil defect.
The assumptions identify the zeroth and first derivatives of the supplied
smooth jets with the observable and its actual product-rule derivative;
all higher derivatives remain explicit, with their actual entry cumulants.
The Taylor remainder is summed only after its one-entry bound is proved. -/
theorem integrated_projected_entry_defect [IsProbabilityMeasure μ]
    {d : ℕ} (P : Pencil k d) (N : ℕ) (hN : 0 < N) (L : ℕ) (hL : 1 ≤ L)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (Gs Y Gt : Ω → Matrix (Fin N) (Fin N) (InternalMatrix d)) (F : Ω → ℂ)
    (δF : (EntryIndex k N × Bool) → Ω → ℂ)
    (D : (EntryIndex k N × Bool) → (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (v : EntryIndex k N × Bool) → (OtherEntry v.1 → ℂ) → BivariateSmoothJet)
    (C : (v : EntryIndex k N × Bool) → (OtherEntry v.1 → ℂ) → ℝ)
    (hD : ∀ v q, q ∈ cumulantRectangle (L,L) → Measurable (D v q))
    (hDi : ∀ v q, q ∈ cumulantRectangle (L,L) →
      Integrable (fun ω => D v q (W.entryTuple N ω)) μ)
    (hFi : ∀ v, Integrable (fun ω => (entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
      D v (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ v y q x, (J v y).value q x.re x.im = D v q (replaceEntry v.1 x y))
    (hC : ∀ v y, 0 ≤ C v y)
    (hderiv : ∀ v y (x : ℂ) p, p ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s| ≤ |x.re| → |t| ≤ |x.im| → ‖(J v y).value p s t‖ ≤ C v y)
    (hCi : ∀ v, Integrable (C v)
      (μ.map (entryRest (fun j ω => W.entryTuple N ω j) v.1)))
    (hzero : ∀ v ω, D v (0,0) (W.entryTuple N ω) =
      φ (physicalEntryDirection P.K v.1 v.2 * Y ω) * F ω)
    (hfirst : ∀ v ω, D v (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω) =
      φ (physicalEntryDirection P.K v.1 v.2 *
        (Gs ω * physicalEntryDirection P.K v.1 v.2 * Y ω +
          Y ω * physicalEntryDirection P.K v.1 v.2 * Gt ω)) * F ω +
      φ (physicalEntryDirection P.K v.1 v.2 * Y ω) * δF v ω)
    (hiword : ∀ v : EntryIndex k N × Bool, Integrable (fun ω =>
      φ (physicalEntryDirection P.K v.1 v.2 *
        (Gs ω * physicalEntryDirection P.K v.1 v.2 * Y ω +
          Y ω * physicalEntryDirection P.K v.1 v.2 * Gt ω)) * F ω) μ)
    (hitest : ∀ v : EntryIndex k N × Bool, Integrable (fun ω =>
      φ (physicalEntryDirection P.K v.1 v.2 * Y ω) * δF v ω) μ) :
    ∃ R : ℂ,
      (∫ ω, φ (P.physicalRandomPart (fun r => W.X N r ω) * Y ω -
        ∑ v : EntryIndex k N × Bool, W.entryCoordinateVariance N v •
          (physicalEntryDirection P.K v.1 v.2 *
            (Gs ω * physicalEntryDirection P.K v.1 v.2 * Y ω +
              Y ω * physicalEntryDirection P.K v.1 v.2 * Gt ω))) * F ω ∂μ) =
        (∑ v, W.entryCoordinateVariance N v *
          ∫ ω, φ (physicalEntryDirection P.K v.1 v.2 * Y ω) * δF v ω ∂μ) +
        (∑ v, ∑ q ∈ cumulantNonlinearOrders L,
          W.entryCumulantCoefficient N v.1 v.2 q * ∫ ω, D v q (W.entryTuple N ω) ∂μ) + R ∧
      ‖R‖ ≤ ∑ v, (∫ y, C v y
        ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) v.1)) *
          (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L := by
  classical
  choose R hR hb using fun v : EntryIndex k N × Bool =>
    W.averaged_entry_cumulant_leading N hN v.1 v.2 L hL (D v) (J v) (C v)
      (hD v) (hDi v) (hFi v) (hJ v) (hC v) (hderiv v) (hCi v)
  refine ⟨∑ v, R v, ?_, ?_⟩
  · calc
      _ = ∫ ω, ∑ v : EntryIndex k N × Bool,
          ((entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
            (φ (physicalEntryDirection P.K v.1 v.2 * Y ω) * F ω) -
          W.entryCoordinateVariance N v *
            (φ (physicalEntryDirection P.K v.1 v.2 *
              (Gs ω * physicalEntryDirection P.K v.1 v.2 * Y ω +
                Y ω * physicalEntryDirection P.K v.1 v.2 * Gt ω)) * F ω)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact W.projected_entry_defect_sum P N ω φ (Gs ω) (Y ω) (Gt ω) (F ω)
      _ = _ := by
        apply finite_cumulant_second_order_cancellation
        · intro v
          simpa only [hzero] using hFi v
        · exact hiword
        · exact hitest
        · intro v
          simpa only [hzero,hfirst] using hR v
  · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v _ => hb v))

end WignerInput
end PolynomialWigner
