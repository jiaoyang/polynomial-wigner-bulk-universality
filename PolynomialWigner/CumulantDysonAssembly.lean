import PolynomialWigner.ActualDysonCumulants
import PolynomialWigner.EntryMatrixExpansion
import PolynomialWigner.ActualEntryJets

/-!
# Cancellation of the leading cumulants in the projected moment identity

The original random pencil term is expanded into actual scalar entry
coordinates. The derivative of the product observable splits into a derivative
of the two-resolvent word and a derivative of the high-moment test. The former
cancels the already computed covariance channels exactly after integration.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner

/-- The product jet records the actual first product-rule derivative in
either coordinate, including conjugate polynomial high-moment tests. -/
theorem smoothJet_product_first (A F : BivariateSmoothJet) (b : Bool) (x y : ℝ) :
    (SmoothTestExpression.mul (.atom A (0,0)) (.atom F (0,0))).smoothJet.value
      (if b then (0,1) else (1,0)) x y =
    A.value (if b then (0,1) else (1,0)) x y * F.value (0,0) x y +
      A.value (0,0) x y * F.value (if b then (0,1) else (1,0)) x y := by
  cases b <;> rfl

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- The unmatched first derivative has zero covariance, for both symmetry
classes and also for the real diagonal entries. -/
theorem entryCumulantCoefficient_crossed (N : ℕ) (hN : 0 < N)
    (a : EntryIndex k N) (b : Bool) :
    W.entryCumulantCoefficient N a b (if b then (1,0) else (0,1)) = 0 := by
  rcases a with ⟨r,⟨⟨i,j⟩,hij⟩⟩
  by_cases he : i = j
  · subst j
    cases b
    · exact (W.entryCumulantCoefficient_diagonal N hN r i false).2
    · simpa using (W.entryCumulantCoefficient_diagonal N hN r i true).1
  · have hlt : i < j := lt_of_le_of_ne hij he
    cases β <;> cases b
    · exact (W.entryCumulantCoefficient_real rfl N hN (r,⟨(i,j),hij⟩) hlt false).2
    · exact (W.entryCumulantCoefficient_real rfl N hN (r,⟨(i,j),hij⟩) hlt true).1
    · exact (W.entryCumulantCoefficient_complex rfl N hN (r,⟨(i,j),hij⟩) hlt false).2
    · exact (W.entryCumulantCoefficient_complex rfl N hN (r,⟨(i,j),hij⟩) hlt true).1

/-- The original projected random-entry term is precisely the finite sum of
scalar coordinate observables used in the proved conditional cumulant formula. -/
theorem projected_random_entry_sum {d : ℕ} (L : Pencil k d) (N : ℕ) (ω : Ω)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (Y : Matrix (Fin N) (Fin N) (InternalMatrix d)) (F : ℂ) :
    φ (L.physicalRandomPart (fun r => W.X N r ω) * Y) * F =
      ∑ v : EntryIndex k N × Bool,
        (entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) *
          (φ (physicalEntryDirection L.K v.1 v.2 * Y) * F) := by
  rw [L.physicalRandomPart_coordinate_expansion _ (W.hermitian N · ω)]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,mul_assoc]
  rfl

/-- The pointwise projected defect is the sum of original scalar entry terms
minus their exact second-cumulant differentiated resolvent contributions. -/
theorem projected_entry_defect_sum {d : ℕ} (L : Pencil k d) (N : ℕ) (ω : Ω)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (Gs Y Gt : Matrix (Fin N) (Fin N) (InternalMatrix d)) (F : ℂ) :
    let U := fun v : EntryIndex k N × Bool => physicalEntryDirection L.K v.1 v.2
    φ (L.physicalRandomPart (fun r => W.X N r ω)*Y -
      ∑ v, W.entryCoordinateVariance N v • (U v * (Gs*U v*Y+Y*U v*Gt))) * F =
    ∑ v : EntryIndex k N × Bool,
      ((entryCoordinate v.2 (W.entryTuple N ω v.1) : ℂ) * (φ (U v*Y)*F) -
        W.entryCoordinateVariance N v * (φ (U v*(Gs*U v*Y+Y*U v*Gt))*F)) := by
  dsimp only
  rw [map_sub,sub_mul,W.projected_random_entry_sum L N ω φ Y F]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_mul,mul_assoc,Finset.sum_sub_distrib]

end WignerInput

/-- Finite integration-by-cumulants cancellation. The covariance derivative
of the matrix word cancels exactly, leaving the derivative of the scalar test,
the higher cumulants, and the Taylor remainder as three explicit sums.
All integrability premises are on the individual actual observables. -/
theorem finite_cumulant_second_order_cancellation {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (h A B D : ι → Ω → ℂ) (F : Ω → ℂ) (c H R : ι → ℂ)
    (hi : ∀ i, Integrable (fun ω => h i ω * (A i ω * F ω)) μ)
    (hB : ∀ i, Integrable (fun ω => B i ω * F ω) μ)
    (hD : ∀ i, Integrable (fun ω => A i ω * D i ω) μ)
    (hCum : ∀ i, (∫ ω, h i ω * (A i ω * F ω) ∂μ) =
      c i * (∫ ω, B i ω * F ω + A i ω * D i ω ∂μ) + H i + R i) :
    (∫ ω, ∑ i, (h i ω * (A i ω * F ω) - c i * (B i ω * F ω)) ∂μ) =
      (∑ i, c i * ∫ ω, A i ω * D i ω ∂μ) + (∑ i, H i) + ∑ i, R i := by
  have hs : ∀ i, Integrable (fun ω => h i ω * (A i ω * F ω) - c i * (B i ω * F ω)) μ :=
    fun i => (hi i).sub ((hB i).const_mul (c i))
  rw [integral_finset_sum Finset.univ (fun i _ => hs i)]
  have heq (i : ι) :
      (∫ ω, h i ω * (A i ω * F ω) - c i * (B i ω * F ω) ∂μ) =
        c i * (∫ ω, A i ω * D i ω ∂μ) + H i + R i := by
    rw [integral_sub (hi i) ((hB i).const_mul (c i)),integral_const_mul,hCum i,
      integral_add (hB i) (hD i)]
    ring
  simp only [heq,Finset.sum_add_distrib]

end PolynomialWigner
