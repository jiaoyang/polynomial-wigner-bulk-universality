import PolynomialWigner.ActualSingleProductJets
import PolynomialWigner.ScalarDysonIdentity
import PolynomialWigner.PolynomialGrowth

/-! Exact scalar coefficient/product identities and integrability for the
single-resolvent cumulant expansion. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1200000

@[simp] theorem normalizedFullTracePairing_physical {d N : ℕ}
    (U T : Matrix (Fin (d+1)×Fin N) (Fin (d+1)×Fin N) ℂ) :
    normalizedFullTracePairing N U T=
      physicalScalarTrace (N:ℂ)⁻¹ (physicalBlocks U*physicalBlocks T) := by
  rw [←map_mul,physicalScalarTrace_apply,trace_physicalBlockMean]
  rfl

namespace Pencil
variable {k d N : ℕ} (P : Pencil k d)

theorem singleEntryCoefficient_zero (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (v : EntryIndex k N × Bool)
    (y : OtherEntry v.1 → ℂ) (x : ℂ) :
    (P.hermitianSingleResolventJet p hP ζ hζ v.1 y
      (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2))).value (0,0) x.re x.im=
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (hermitianMatricesFromEntries (replaceEntry v.1 x y))) := by
  rw [P.hermitianSingleResolventJet_value,normalizedFullTracePairing_physical,
    P.physicalBlocks_actualHermitianDirections]
  rfl

theorem singleEntryCoefficient_first (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (v : EntryIndex k N × Bool)
    (y : OtherEntry v.1 → ℂ) (x : ℂ) :
    let U := physicalEntryDirection P.K v.1 v.2
    let G := P.physicalResolvent ζ (hermitianMatricesFromEntries (replaceEntry v.1 x y))
    (P.hermitianSingleResolventJet p hP ζ hζ v.1 y
      (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2))).value
        (if v.2 then (0,1) else (1,0)) x.re x.im=
      physicalScalarTrace (N:ℂ)⁻¹ (U*G*U*G) := by
  dsimp only
  rw [P.hermitianSingleResolventJet_first,normalizedFullTracePairing_physical]
  simp only [map_mul,P.physicalBlocks_actualHermitianDirections,Pencil.physicalResolvent,Matrix.mul_assoc]
end Pencil

section Product
variable {k d N : ℕ} (P : Pencil k d) (p : NCPolynomial k) (hP : P.Realizes p)
    (ζ : ℂ) (hζ : ζ.im≠0) (l : List (SingleResolventTraceData d))

def singleTraceProductDerivative (v : EntryIndex k N × Bool) : (EntryIndex k N → ℂ) → ℂ :=
  entryJetObservable v.1 (singleTraceProductJet P p hP l v.1) (if v.2 then (0,1) else (1,0))

theorem singleEntryProductDerivative_zero (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    singleEntryProductDerivative P p hP ζ hζ l v (0,0) z=
      physicalScalarTrace (N:ℂ)⁻¹ (physicalEntryDirection P.K v.1 v.2*
        P.physicalResolvent ζ (hermitianMatricesFromEntries z))*
      singleTraceProductValue P l (hermitianMatricesFromEntries z) := by
  have hz : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1=>z j)=z :=
    replaceEntry_original (fun j z=>z j) v.1 z
  change _*_=_
  simp only [SmoothTestExpression.eval]
  rw [P.singleEntryCoefficient_zero,singleTraceProductJet_value,hz]

theorem singleEntryProductDerivative_first (v : EntryIndex k N × Bool) (z : EntryIndex k N → ℂ) :
    let U := physicalEntryDirection P.K v.1 v.2
    let G := P.physicalResolvent ζ (hermitianMatricesFromEntries z)
    singleEntryProductDerivative P p hP ζ hζ l v (if v.2 then (0,1) else (1,0)) z=
      physicalScalarTrace (N:ℂ)⁻¹ (U*G*U*G)*singleTraceProductValue P l (hermitianMatricesFromEntries z)+
      physicalScalarTrace (N:ℂ)⁻¹ (U*G)*singleTraceProductDerivative P p hP l v z := by
  have hz : replaceEntry v.1 (z v.1) (fun j : OtherEntry v.1=>z j)=z :=
    replaceEntry_original (fun j z=>z j) v.1 z
  dsimp only
  unfold singleEntryProductDerivative entryJetObservable singleEntryProductJet
  rw [smoothJet_product_first,P.singleEntryCoefficient_first,P.singleEntryCoefficient_zero,
    singleTraceProductJet_value,hz]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → (EntryIndex k N → ℂ)) (hZ : Measurable Z)
    (R : (EntryIndex k N → ℂ) → ℝ) (hR : ∀ z,1≤R z)
    (hRi : ∀ m : ℕ,Integrable (fun ω=>R (Z ω)^m) μ)
    (hζG : NormPolynomialBound R (fun z=>(P.evaluate ζ (hermitianMatricesFromEntries z))⁻¹))
    (hG : ∀ S∈l,NormPolynomialBound R (fun z=>(P.evaluate S.z (hermitianMatricesFromEntries z))⁻¹))

include hZ hR hRi hζG hG

theorem integrable_singleEntryProductDerivative (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
    Integrable (fun ω=>singleEntryProductDerivative P p hP ζ hζ l v q (Z ω)) μ := by
  obtain ⟨C,hC,r,hb⟩ := polynomialBound_singleEntryProductDerivative P p hP ζ hζ l R hR hζG hG v q
  apply NormPolynomialBound.integrable (R:=fun ω=>R (Z ω)) (⟨C,hC,r,fun ω=>hb (Z ω)⟩)
  · exact ((continuous_singleEntryProductDerivative P p hP ζ hζ l v q).measurable.comp hZ).aestronglyMeasurable
  · exact hRi

theorem integrable_coordinate_singleEntryProductDerivative
    (hentry : ∀ z a,‖z a‖≤R z) (v : EntryIndex k N × Bool) (q : ℕ×ℕ) :
    Integrable (fun ω=>(entryCoordinate v.2 (Z ω v.1):ℂ)*
      singleEntryProductDerivative P p hP ζ hζ l v q (Z ω)) μ := by
  have hc : NormPolynomialBound R (fun z=>(entryCoordinate v.2 (z v.1):ℂ)) := by
    refine ⟨1,zero_le_one,1,fun z=>?_⟩
    simpa only [one_mul,pow_one] using (norm_entryCoordinate_le v.2 (z v.1)).trans (hentry z v.1)
  obtain ⟨C,hC,r,hb⟩ := hc.mul
    (polynomialBound_singleEntryProductDerivative P p hP ζ hζ l R hR hζG hG v q) hR
  apply NormPolynomialBound.integrable (R:=fun ω=>R (Z ω)) (⟨C,hC,r,fun ω=>hb (Z ω)⟩)
  · apply Measurable.aestronglyMeasurable
    exact (((Complex.measurable_ofReal.comp (measurable_entryCoordinate v.2)).comp
      ((measurable_pi_apply v.1).comp hZ)).mul
      ((continuous_singleEntryProductDerivative P p hP ζ hζ l v q).measurable.comp hZ))
  · exact hRi

theorem integrable_singleCoefficientTestProduct (v : EntryIndex k N × Bool) (qA qF : ℕ×ℕ) :
    Integrable (fun ω=>
      (P.hermitianSingleResolventJet p hP ζ hζ v.1 (fun j=>Z ω j)
        (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2))).value qA (Z ω v.1).re (Z ω v.1).im*
      (singleTraceProductJet P p hP l v.1 (fun j=>Z ω j)).value qF (Z ω v.1).re (Z ω v.1).im) μ := by
  have hbA := P.polynomialBound_hermitianSingleResolventJet p hP ζ hζ R hR hζG v.1
    (normalizedFullTracePairing N (P.actualHermitianDirections v.1 v.2)) qA
  have hbF := polynomialBound_singleTraceProductJet P p hP l R hR hG v.1 qF
  obtain ⟨C,hC,r,hb⟩ := hbA.mul hbF hR
  apply NormPolynomialBound.integrable (R:=fun ω=>R (Z ω)) (⟨C,hC,r,fun ω=>hb (Z ω)⟩)
  · exact ((((P.continuous_hermitianSingleResolventJet p hP ζ hζ v.1 _ qA).mul
      (continuous_singleTraceProductJet P p hP l v.1 qF)).measurable).comp hZ).aestronglyMeasurable
  · exact hRi
end Product
end PolynomialWigner
