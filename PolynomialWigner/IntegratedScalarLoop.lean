import PolynomialWigner.ScalarDysonIdentity
import PolynomialWigner.IntegratedCumulantIdentity

/-! The scalar loop identity obtained by genuine entry conditioning and
cumulant expansion. Derivative and integrability hypotheses are retained
explicitly here, for subsequent discharge by the microscopic jet bounds. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)
variable {d : ℕ} (P : Pencil k d) (N : ℕ) (z : ℂ)
local notation "𝒢" => (fun ω => P.physicalResolvent z (fun r => W.X N r ω))
local notation "τ" => physicalScalarTrace (m:=Fin (d+1)) (n:=Fin N) (N:ℂ)⁻¹

/-- Exact finite-size scalar loop equation, with higher cumulants and the
actual quantitative Taylor remainder. No expectation-level expansion is
assumed. The displayed jets are required to be the genuine product jets. -/
theorem integrated_scalar_loop_identity [IsProbabilityMeasure μ]
    (p : NCPolynomial k) (hP : P.Realizes p) (hN : 0<N) (hz : z.im≠0)
    (L : ℕ) (hL : 1≤L) (F : Ω → ℂ)
    (δF : (EntryIndex k N × Bool) → Ω → ℂ)
    (D : (EntryIndex k N × Bool) → (ℕ × ℕ) → (EntryIndex k N → ℂ) → ℂ)
    (J : (v : EntryIndex k N × Bool) → (OtherEntry v.1 → ℂ) → BivariateSmoothJet)
    (C : (v : EntryIndex k N × Bool) → (OtherEntry v.1 → ℂ) → ℝ)
    (hD : ∀ v q, q ∈ cumulantRectangle (L,L) → Measurable (D v q))
    (hDi : ∀ v q, q ∈ cumulantRectangle (L,L) →
      Integrable (fun ω => D v q (W.entryTuple N ω)) μ)
    (hFi : ∀ v, Integrable (fun ω => (entryCoordinate v.2 (W.entryTuple N ω v.1):ℂ) *
      D v (0,0) (W.entryTuple N ω)) μ)
    (hJ : ∀ v y q x, (J v y).value q x.re x.im = D v q (replaceEntry v.1 x y))
    (hC : ∀ v y, 0≤C v y)
    (hderiv : ∀ v y (x : ℂ) q, q ∈ cumulantRectangle (L+1,L+1) →
      ∀ s t, |s|≤|x.re| → |t|≤|x.im| → ‖(J v y).value q s t‖≤C v y)
    (hCi : ∀ v, Integrable (C v)
      (μ.map (entryRest (fun j ω => W.entryTuple N ω j) v.1)))
    (hzero : ∀ v ω, D v (0,0) (W.entryTuple N ω)=
      τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * F ω)
    (hfirst : ∀ v ω, D v (if v.2 then (0,1) else (1,0)) (W.entryTuple N ω)=
      τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω *
        physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * F ω +
      τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * δF v ω)
    (hiword : ∀ v : EntryIndex k N × Bool, Integrable (fun ω =>
      τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω *
        physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * F ω) μ)
    (hitest : ∀ v : EntryIndex k N × Bool, Integrable (fun ω =>
      τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * δF v ω) μ) :
    ∃ R : ℂ,
      (∫ ω, (quadraticDefect (d+1) (P.constant z) (varianceMap P.K)
          (physicalBlockMean (N:ℂ)⁻¹ (𝒢 ω)) +
        τ (W.actualCovarianceError P N (𝒢 ω) * 𝒢 ω)) * F ω ∂μ) =
      -((∑ v, W.entryCoordinateVariance N v *
          ∫ ω, τ (physicalEntryDirection P.K v.1 v.2 * 𝒢 ω) * δF v ω ∂μ) +
        (∑ v,∑ q ∈ cumulantNonlinearOrders L,
          W.entryCumulantCoefficient N v.1 v.2 q * ∫ ω, D v q (W.entryTuple N ω) ∂μ) + R) ∧
      ‖R‖≤∑ v, (∫ y, C v y
        ∂μ.map (entryRest (fun j ω => W.entryTuple N ω j) v.1)) *
          (Real.sqrt N)⁻¹ ^ (L+2) * W.entryRemainderConstant L := by
  classical
  obtain ⟨R,hR,hb⟩ := W.integrated_projected_entry_defect P N hN L hL τ
    𝒢 𝒢 (fun _ => 0) F δF D J C hD hDi hFi hJ hC hderiv hCi hzero
    (by simpa only [mul_zero,add_zero,Matrix.mul_assoc] using hfirst)
    (by simpa only [mul_zero,add_zero,Matrix.mul_assoc] using hiword) hitest
  refine ⟨R,?_,hb⟩
  rw [←hR,←integral_neg]
  apply integral_congr_ae
  filter_upwards [] with ω
  rw [W.actual_scalar_dyson_coordinate_identity P p hP N hN z hz ω]
  rw [neg_mul]
  congr 1
  rw [map_sub,sub_mul,W.projected_random_entry_sum P N ω τ (𝒢 ω) (F ω)]
  simp only [mul_zero,add_zero,map_sum,map_smul,smul_eq_mul,
    Finset.sum_mul,Finset.sum_sub_distrib,sub_mul,Matrix.mul_assoc,mul_assoc]

end WignerInput
end PolynomialWigner
