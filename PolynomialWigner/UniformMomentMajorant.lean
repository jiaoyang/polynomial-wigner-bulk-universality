import PolynomialWigner.MomentConstantGrowth
import PolynomialWigner.CompactMajorantMoments

/-! Uniform rough bounds for canonical Taylor majorants and their moments. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace PolynomialWigner
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A uniform rough bound for the undifferentiated resolvents gives a uniform
rough bound for the exact compact Taylor majorant. Both constants are chosen
before physical dimension, entry, and random tuple. -/
theorem actualEntryMomentMajorant_uniform_bound_at {k d N : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (_hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hN : 0 < N)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional φ (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ S ∈ T::l, ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) :
    ∀ (v : EntryIndex k N × Bool) z,
      entryJetMajorant (actualEntryMomentDerivative P p hP T l m φ v) v.1 L z ≤
        (actualMomentRoughConstant (d := d) K CB P₀ l.length m L *
          (max 1 C)^actualMomentRoughDegree l.length m L) *
        ((N : ℝ)*entryNormEnvelope z)^(r*actualMomentRoughDegree l.length m L+2*m+2) := by
  intro v z
  let R := (N : ℝ)*entryNormEnvelope z
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hN1 (entryNormEnvelope_one_le z)
  have hnR : (N : ℝ) ≤ R := le_mul_of_one_le_right (Nat.cast_nonneg _) (entryNormEnvelope_one_le z)
  let M := max 1 C * R^r
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hR)
  have hg : ∀ t ∈ entryUnitSquare, ∀ S ∈ T::l, ∀ (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs)
        (hermitianMatricesFromEntries (contractEntry v.1 z t)))⁻¹) i j‖ ≤ M := by
    intro t ht S hS b i j
    have henv : 0 ≤ entryNormEnvelope (contractEntry v.1 z t) :=
      zero_le_one.trans (entryNormEnvelope_one_le _)
    apply (hrough S hS (contractEntry v.1 z t) b i j).trans
    apply mul_le_mul (le_max_right _ _) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (entryNormEnvelope_contract_le v.1 z t ht) (Nat.cast_nonneg _)
  have hb := actualEntryMomentMajorant_bound P p hP T l m L φ v z M K CB P₀
    (zero_le_one.trans hM) hK hP₀ hN hKentries hB hD (hφ v) hg
  have hc := actualMomentMajorantConstant_le_rough (d := d) M K CB P₀ l.length m L hM hK hCB hP₀
  have ha := actualMomentRoughConstant_nonneg (d := d) K CB P₀ l.length m L hK hCB hP₀
  apply hb.trans
  calc
    _ ≤ (actualMomentRoughConstant (d := d) K CB P₀ l.length m L *
        M^actualMomentRoughDegree l.length m L) * R^(2*m+2) :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hnR _)
        (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg ha (pow_nonneg (zero_le_one.trans hM) _))
    _ = _ := by
      dsimp [M,R]
      rw [mul_pow,←pow_mul,show r*actualMomentRoughDegree l.length m L+2*m+2 =
        r*actualMomentRoughDegree l.length m L+(2*m+2) by omega,pow_add]
      ring

/-- A uniform rough bound for the undifferentiated resolvents gives a uniform
rough bound for the exact compact Taylor majorant. Both constants are chosen
before physical dimension, entry, and random tuple. -/
theorem actualEntryMomentMajorant_uniform_bound {k d : ℕ} (P : Pencil k d)
    (p : NCPolynomial k) (hP : P.Realizes p) (T : TwoResolventTraceData d)
    (l : List (TwoResolventTraceData d)) (m L : ℕ)
    (φ : ∀ N, Matrix (Fin N) (Fin N) (InternalMatrix d) →ₗ[ℂ] ℂ)
    (C K CB P₀ : ℝ) (r : ℕ) (_hC : 0 ≤ C) (hK : 0 ≤ K) (hCB : 0 ≤ CB) (hP₀ : 0 ≤ P₀)
    (hKentries : ∀ r i j, ‖P.K r i j‖ ≤ K)
    (hB : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Ba i j‖) ≤ CB)
    (hD : ∀ S ∈ T::l, (∑ i, ∑ j, ‖S.Bb i j‖) ≤ P₀)
    (hφ : ∀ N, 0 < N → ∀ v : EntryIndex k N × Bool, ∀ U A, 0 ≤ A → (∀ i j, ‖U i j‖ ≤ A) →
      ‖physicalWordFunctional (φ N) (physicalEntryDirection P.K v.1 v.2) U‖ ≤ P₀*A)
    (hrough : ∀ S ∈ T::l, ∀ N, 0 < N → ∀ (z : EntryIndex k N → ℂ) (b : Bool) i j,
      ‖((P.evaluate (if b then S.zt else S.zs) (hermitianMatricesFromEntries z))⁻¹) i j‖ ≤
        C*((N : ℝ)*entryNormEnvelope z)^r) :
    ∀ N, 0 < N → ∀ (v : EntryIndex k N × Bool) z,
      entryJetMajorant (actualEntryMomentDerivative P p hP T l m (φ N) v) v.1 L z ≤
        (actualMomentRoughConstant (d := d) K CB P₀ l.length m L *
          (max 1 C)^actualMomentRoughDegree l.length m L) *
        ((N : ℝ)*entryNormEnvelope z)^(r*actualMomentRoughDegree l.length m L+2*m+2) := by
  intro N hN v z
  exact actualEntryMomentMajorant_uniform_bound_at P p hP T l m L (φ N) C K CB P₀ r
    _hC hK hCB hP₀ hN hKentries hB hD (hφ N hN) (fun S hS z b i j =>
      hrough S hS N hN z b i j) v z

namespace WignerInput
variable {k : ℕ} {β : Beta} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (W : WignerInput k β Ω μ)

/-- Uniform polynomial envelope growth yields uniform polynomial weighted
second moments, with an explicit exponent independent of physical dimension. -/
theorem uniform_majorant_second_moments [IsProbabilityMeasure μ]
    (C : ∀ N, (EntryIndex k N × Bool) → (EntryIndex k N → ℂ) → ℝ)
    (hC : ∀ N v z, 0 ≤ C N v z) (hCm : ∀ N v, Measurable (C N v))
    (A : ℝ) (s J : ℕ) (hA : 0 ≤ A)
    (hbound : ∀ N, 0 < N → ∀ v z, C N v z ≤ A*((N : ℝ)*entryNormEnvelope z)^s) :
    ∀ N, 0 < N → ∀ v q, q ≤ J →
      Integrable (fun ω => (C N v (W.entryTuple N ω)*‖W.entryTuple N ω v.1‖^q)^2) μ ∧
      (∫ ω, (C N v (W.entryTuple N ω)*‖W.entryTuple N ω v.1‖^q)^2 ∂μ) ≤
        (A^2 * (((k : ℝ)+1)^(2*(s+J)) * (1+(k : ℝ)*W.entryMomentConstant (2*(s+J))))) *
          (N : ℝ)^(2*(3*s+2*J+1)) := by
  intro N hN v q hq
  have hb := W.weighted_majorant_second_moments N hN v.1 (C N v) (hCm N v) (hC N v)
    (A*(N : ℝ)^s) s J (by positivity)
    (fun z => by simpa only [mul_pow,mul_assoc] using hbound N hN v z) q hq
  refine ⟨hb.1,hb.2.trans_eq ?_⟩
  rw [mul_pow,←pow_mul]
  rw [show 2*(3*s+2*J+1)=s*2+2*(2*(s+J)+1) by omega,pow_add]
  ring

end WignerInput
end PolynomialWigner
